# Build Stage G glue groups from BLUEPRINT.md: every non-leaf (pending node with children), grouped by file,
# ordered top-down (BFS from main-n4). Usage: pwsh .blueprint/genGlue.ps1 [-Only id,...] [-Out path]
param([string[]]$Only = @(), [string]$Out = "", [int]$Concurrency = 4)
$Only = @($Only | ForEach-Object { $_ -split "," } | Where-Object { $_ -ne "" })
$root = Split-Path -Parent $PSScriptRoot
$text = [IO.File]::ReadAllText((Join-Path $root 'BLUEPRINT.md')) -replace "`r", ''
$lines = $text -split "`n"
$nodes = [ordered]@{}; $cur = $null; $field = $null; $pending = $null; $buf = ''
function Parse-List($s) { $i = ($s -replace '^[^\[]*\[', '') -replace '\].*$', ''; @($i -split ',' | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne '' }) }
foreach ($ln in $lines) {
  if ($ln -match '^### (\S+)\s*$') { $cur = [ordered]@{ id = $Matches[1]; decl = ''; status = ''; children = @(); sketch = '' }; $nodes[$Matches[1]] = $cur; $pending = $null; continue }
  if (-not $cur) { continue }
  if ($pending) { $buf += ' ' + $ln.Trim(); if ($ln.Contains(']')) { $cur[$pending] = Parse-List $buf; $pending = $null } }
  if ($ln -match '^- decl: (\S+)') { $cur.decl = $Matches[1] }
  if ($ln -match 'status: ([a-z]+)') { if (-not $cur.status) { $cur.status = $Matches[1] } }
  $m = [regex]::Match($ln, 'children( \(tentative\))?: \[')
  if ($m.Success) { $buf = $ln.Substring($m.Index); if ($buf.Contains(']')) { $cur.children = Parse-List $buf } else { $pending = 'children' } }
  if ($ln -match '^- sketch: (.*)$') { $cur.sketch = $Matches[1]; $field = 'sketch'; continue }
  if ($field -eq 'sketch' -and $ln -match '^  (.*)$') { $cur.sketch += ' ' + $Matches[1]; continue }
  $field = $null
}
# BFS order from the headline
$order = New-Object System.Collections.Generic.List[string]; $seen = @{}; $q = New-Object System.Collections.Generic.Queue[string]
$q.Enqueue('main-n4'); $seen['main-n4'] = $true
while ($q.Count -gt 0) { $x = $q.Dequeue(); $order.Add($x); foreach ($c in $nodes[$x].children) { if ($nodes.Contains($c) -and -not $seen[$c]) { $seen[$c] = $true; $q.Enqueue($c) } } }
$glue = @($order | Where-Object { $nodes[$_].status -eq 'pending' -and $nodes[$_].children.Count -gt 0 -and ($Only.Count -eq 0 -or $Only -contains $_) })
$unreached = @($nodes.Keys | Where-Object { -not $seen[$_] })
function File-Of($d) { if ($d -match '^([^:]+):') { $Matches[1] } else { 'n/a' } }
$groups = [ordered]@{}
foreach ($id in $glue) { $n = $nodes[$id]; $f = File-Of $n.decl; if (-not $groups.Contains($f)) { $groups[$f] = New-Object System.Collections.ArrayList }
  $kids = @($n.children | ForEach-Object { [ordered]@{ id = $_; decl = $(if ($nodes.Contains($_)) { $nodes[$_].decl } else { '?' }) } })
  $short = ($n.decl -split ':')[-1] -replace '^.*\.', ''
  $hintPath = Join-Path $root ".blueprint/hints/$short.lean"
  $hint = $(if (Test-Path $hintPath) { $hintPath } else { '' })
  [void]$groups[$f].Add([ordered]@{ id = $id; decl = $n.decl; sketch = $n.sketch; children = $kids; hint = $hint }) }
$context = 'PROJECT: Lean 4 project at D:\27621\lean\HarmonicMap (Windows; Git Bash + PowerShell; no python). Lean v4.36.0, Mathlib v4.36.0 (fc4f59e5) at .lake/packages/mathlib. BLUEPRINT.md indexes the proof tree of the smooth th:main, n = 4 (main.tex is the source of truth). Statement.lean statements and the Defs/* definitions are FROZEN (you may add imports and write proof bodies, never change a statement). Conventions: Mathlib Δ; gradNormSq = Σᵢ‖Df eᵢ‖²; homExt u x = u(‖x‖⁻¹•x); C^∞ = ContDiff ℝ ∞ (open scoped ContDiff); sphereMeasure normalized; [FiniteDimensional ℝ F] for F-valued integrals.'
$obj = [ordered]@{ concurrency = $Concurrency; context = $context; groups = @($groups.Keys | ForEach-Object { [ordered]@{ file = $_; nodes = @($groups[$_]) } }) }
$json = $obj | ConvertTo-Json -Depth 8
if ($Out) { [IO.File]::WriteAllText($Out, $json) } else { $json }
Write-Host ("glue nodes: {0} in {1} files; BFS-unreached nodes: {2}" -f $glue.Count, $groups.Count, ($unreached -join ', '))
