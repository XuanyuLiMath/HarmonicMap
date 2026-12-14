# Build Stage D audit tasks from BLUEPRINT.md.
# Usage: pwsh .blueprint/genTasks.ps1 [-Only id1,id2,...] [-Out path]
# Emits a JSON object { concurrency, context, tasks } for the stageD workflow.
param(
  [string[]]$Only = @(),
  [string[]]$Exclude = @(),
  [string]$Out = "",
  [int]$Concurrency = 5
)
$root = Split-Path -Parent $PSScriptRoot
$text = [IO.File]::ReadAllText((Join-Path $root 'BLUEPRINT.md')) -replace "`r", ''
$lines = $text -split "`n"

$nodes = [ordered]@{}
$cur = $null
$field = $null
function New-Node($id) { [ordered]@{ id = $id; decl = ''; status = ''; parents = @(); children = @(); sketch = '' } }
function Parse-List($s) {
  $inside = ($s -replace '^[^\[]*\[', '') -replace '\].*$', ''
  @($inside -split ',' | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne '' })
}
$buf = ''
$pending = $null
foreach ($ln in $lines) {
  if ($ln -match '^### (\S+)\s*$') { $cur = New-Node $Matches[1]; $nodes[$Matches[1]] = $cur; $pending = $null; continue }
  if (-not $cur) { continue }
  if ($pending) {
    $buf += ' ' + $ln.Trim()
    if ($ln.Contains(']')) { $cur[$pending] = Parse-List $buf; $pending = $null }
  }
  if ($ln -match '^- decl: (\S+)') { $cur.decl = $Matches[1] }
  if ($ln -match 'status: ([a-z]+)') { if (-not $cur.status) { $cur.status = $Matches[1] } }
  foreach ($k in @('parents', 'children')) {
    $m = [regex]::Match($ln, "$k( \(tentative\))?: \[")
    if ($m.Success) {
      $buf = $ln.Substring($m.Index)
      if ($buf.Contains(']')) { $cur[$k] = Parse-List $buf } else { $pending = $k }
    }
  }
  if ($ln -match '^- sketch: (.*)$') { $cur.sketch = $Matches[1]; $field = 'sketch'; continue }
  if ($field -eq 'sketch' -and $ln -match '^  (.*)$') { $cur.sketch += ' ' + $Matches[1]; continue }
  $field = $null
}

$all = @($nodes.Values)
$Only = @($Only | ForEach-Object { $_ -split "," } | Where-Object { $_ -ne "" })
$Exclude = @($Exclude | ForEach-Object { $_ -split "," } | Where-Object { $_ -ne "" })
if ($Only.Count -gt 0) { $sel = @($all | Where-Object { $Only -contains $_.id }) } else { $sel = $all }
$sel = @($sel | Where-Object { $Exclude -notcontains $_.id })
function File-Of($n) { if ($n.decl -match '^([^:]+):') { $Matches[1] } else { 'n/a' } }

$tasks = @()
# D.1 citation: infra nodes and port leaves
$cit = @($sel | Where-Object { $_.status -eq 'infra' -or $_.decl -like 'HarmonicMap/Port/*' })
if ($cit.Count -gt 0) { $tasks += [ordered]@{ key = 'citation'; mode = 'citation'; lens = 'none'; nodes = $cit } }
# D.2 dependency: non-leaf (pending with children), grouped by file, two lenses
$nonleaf = @($sel | Where-Object { $_.status -eq 'pending' -and $_.children.Count -gt 0 })
foreach ($g in ($nonleaf | Group-Object { File-Of $_ })) {
  $k = ($g.Name -replace '^HarmonicMap/', '' -replace '\.lean$', '' -replace '/', '-')
  foreach ($lens in @('logical', 'quantitative')) { $tasks += [ordered]@{ key = "dep-$k-$lens"; mode = 'dependency'; lens = $lens; nodes = @($g.Group) } }
}
# D.3 / D.3b: every declared node (leaf and non-leaf), grouped by file
$declared = @($sel | Where-Object { $_.decl -and $_.decl -ne 'n/a' -and $_.status -ne 'infra' })
foreach ($g in ($declared | Group-Object { File-Of $_ })) {
  $k = ($g.Name -replace '^HarmonicMap/', '' -replace '\.lean$', '' -replace '/', '-')
  $tasks += [ordered]@{ key = "adv-$k"; mode = 'adversarial'; lens = 'none'; nodes = @($g.Group) }
  $tasks += [ordered]@{ key = "deg-$k"; mode = 'degeneracy'; lens = 'none'; nodes = @($g.Group) }
}
# D.3a completeness: whole tree, split by the two headline subtrees
if ($Only.Count -eq 0) {
  $top = @($all | Where-Object { @('main-n4', 'link-of-homogeneous', 'link-classification-d3') -contains $_.id })
  $tasks += [ordered]@{ key = 'completeness-link-of-homogeneous'; mode = 'completeness'; lens = 'none'; nodes = @($top | Where-Object { $_.id -ne 'link-classification-d3' }) }
  $tasks += [ordered]@{ key = 'completeness-link-classification-d3'; mode = 'completeness'; lens = 'none'; nodes = @($top | Where-Object { $_.id -ne 'link-of-homogeneous' }) }
}

$context = @'
PROJECT: Lean 4 project at D:\27621\lean\HarmonicMap (Windows; Git Bash + PowerShell; no python). Lean v4.36.0, Mathlib v4.36.0 (commit fc4f59e5) at .lake/packages/mathlib. Goal: the smooth version of main.tex th:main for n = 4 (headline HarmonicMap/Statement.lean:HarmonicMap.main_n4, FROZEN statements), through link_of_homogeneous (main.tex l.258–271) and link_classification_d3 (eq:defect, lem:pairs eq:all, pr:low d = 3). BLUEPRINT.md is the proof-tree index: every node has a decl pointer to its ON-DISK declaration (the single source of the signature), a status (leaf = genuine-math leaf with sorry body; pending = non-leaf whose glue will be written from its children; infra = proven project/ported code), parents, children and a proof sketch. Pinned conventions (BLUEPRINT.md header): Mathlib Δ (non-positive); gradNormSq f x = Σᵢ ‖Df(x) eᵢ‖² over stdOrthonormalBasis; extrinsic sphere calculus via homExt u x = u(‖x‖⁻¹•x); C^∞ = ContDiff ℝ ∞ (open scoped ContDiff), never ω; integrals over S^d use the normalized sphereMeasure (probability measure); raw polar coordinates use volume.toSphere / volumeIoiPow; F-valued Bochner integrals need a complete target ([FiniteDimensional ℝ F]); h = hShift d = (d−1)²/4. Paper: main.tex (read the cited lines). External sources: REUSE.md.
'@
$obj = [ordered]@{ concurrency = $Concurrency; context = $context.Trim(); tasks = $tasks }
$json = $obj | ConvertTo-Json -Depth 8
if ($Out) { [IO.File]::WriteAllText($Out, $json) } else { $json }
Write-Host ("tasks: {0}  (nodes parsed: {1}, selected: {2})" -f $tasks.Count, $all.Count, $sel.Count)
