R='D:/27621/lean/HarmonicMap/HarmonicMap/'
F={'Link/ColumnForms.lean':{10:('1237–1262','1243–1256'),68:('lines 1251–1253','line 1245'),170:('lines 1256–1258','line 1250')},
'SixSphere/ColumnFormula.lean':{9:('1237–1282','1229–1287'),95:('1259–1260','1251–1252'),160:('lines 1256–1258','line 1250'),349:('line 1278','lines 1261–1266'),380:('1237–1300','1229–1287')},
'SixSphere/OmittedColumns.lean':{28:('1283–1287','1267–1277'),92:('1264–1267','1257–1259')},
'SixSphere/LinearHeight.lean':{9:('line 1283','lines 1270–1271'),10:('1304–1312','1272–1280'),26:('line 1283','lines 1270–1271'),122:('1304–1308','1274–1280'),216:('1304–1312','1270–1280')},
'SixSphere/EightScalar.lean':{8:('1316–1349','1301–1336'),16:('1316–1322','1301–1309'),68:('1343–1349','1328–1335'),86:('1323–1349','1312–1331')},
'SixSphere/FirstColumn.lean':{10:('1283–1349','1289–1336'),76:('1283–1349','1312–1336')}}
for f,d in F.items():
    L=open(R+f,encoding='utf-8',newline='').read().split('\n')
    for n,(a,b) in d.items():
        assert L[n-1].count(a)==1,(f,n); L[n-1]=L[n-1].replace(a,b)
        if len(L[n-1].rstrip('\r'))>100: print('long',f,n)
    open(R+f,'w',encoding='utf-8',newline='').write('\n'.join(L))
