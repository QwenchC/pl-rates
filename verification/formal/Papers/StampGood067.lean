import Papers.StampValues067
import Papers.StampPair067X00
import Papers.StampPair067X01
import Papers.StampPair067X02
import Papers.StampPair067X03
import Papers.StampPair067X04
import Papers.StampPair067X05
import Papers.StampPair067X06
import Papers.StampPair067X07
import Papers.StampPair067X08
import Papers.StampPair067X09
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C067
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
theorem good : cert.path.Good := by
  apply use_boxes
  exact (cutX (f:=cert.path.chord) (i₁:=0) (m:=1) (i₂:=0) (n:=1) (cutY (f:=cert.path.chord) (i₁:=0) (m:=2) (i₂:=0) (n:=1) (cutX (f:=cert.path.chord) (i₁:=0) (m:=2) (i₂:=0) (n:=2) (cutY (f:=cert.path.chord) (i₁:=0) (m:=4) (i₂:=0) (n:=2) (cutX (f:=cert.path.chord) (i₁:=0) (m:=4) (i₂:=0) (n:=4) (cutY (f:=cert.path.chord) (i₁:=0) (m:=8) (i₂:=0) (n:=4) (cutX (f:=cert.path.chord) (i₁:=0) (m:=8) (i₂:=0) (n:=8) (cutY (f:=cert.path.chord) (i₁:=0) (m:=16) (i₂:=0) (n:=8) cell0
    cell1)
    (cutY (f:=cert.path.chord) (i₁:=1) (m:=16) (i₂:=0) (n:=8) cell2
    cell3))
    cell4)
    cell5)
    (cutX (f:=cert.path.chord) (i₁:=0) (m:=4) (i₂:=1) (n:=4) cell6
    cell7))
    (cutY (f:=cert.path.chord) (i₁:=1) (m:=4) (i₂:=0) (n:=2) (cutX (f:=cert.path.chord) (i₁:=1) (m:=4) (i₂:=0) (n:=4) cell8
    (cutY (f:=cert.path.chord) (i₁:=3) (m:=8) (i₂:=0) (n:=4) cell9
    cell10))
    (cutX (f:=cert.path.chord) (i₁:=1) (m:=4) (i₂:=1) (n:=4) cell11
    (cutY (f:=cert.path.chord) (i₁:=3) (m:=8) (i₂:=1) (n:=4) cell12
    (cutX (f:=cert.path.chord) (i₁:=3) (m:=8) (i₂:=3) (n:=8) (cutY (f:=cert.path.chord) (i₁:=6) (m:=16) (i₂:=3) (n:=8) (cutX (f:=cert.path.chord) (i₁:=6) (m:=16) (i₂:=6) (n:=16) cell13
    (cutY (f:=cert.path.chord) (i₁:=13) (m:=32) (i₂:=6) (n:=16) cell14
    (cutX (f:=cert.path.chord) (i₁:=13) (m:=32) (i₂:=13) (n:=32) (cutY (f:=cert.path.chord) (i₁:=26) (m:=64) (i₂:=13) (n:=32) cell15
    cell16)
    (cutY (f:=cert.path.chord) (i₁:=27) (m:=64) (i₂:=13) (n:=32) (cutX (f:=cert.path.chord) (i₁:=27) (m:=64) (i₂:=26) (n:=64) cell17
    (cutY (f:=cert.path.chord) (i₁:=55) (m:=128) (i₂:=26) (n:=64) cell18
    cell19))
    cell20))))
    cell21)
    (cutY (f:=cert.path.chord) (i₁:=7) (m:=16) (i₂:=3) (n:=8) (cutX (f:=cert.path.chord) (i₁:=7) (m:=16) (i₂:=6) (n:=16) (cutY (f:=cert.path.chord) (i₁:=14) (m:=32) (i₂:=6) (n:=16) cell22
    (cutX (f:=cert.path.chord) (i₁:=14) (m:=32) (i₂:=13) (n:=32) (cutY (f:=cert.path.chord) (i₁:=28) (m:=64) (i₂:=13) (n:=32) cell23
    cell24)
    (cutY (f:=cert.path.chord) (i₁:=29) (m:=64) (i₂:=13) (n:=32) cell25
    cell26)))
    (cutY (f:=cert.path.chord) (i₁:=15) (m:=32) (i₂:=6) (n:=16) cell27
    (cutX (f:=cert.path.chord) (i₁:=15) (m:=32) (i₂:=13) (n:=32) (cutY (f:=cert.path.chord) (i₁:=30) (m:=64) (i₂:=13) (n:=32) cell28
    cell29)
    (cutY (f:=cert.path.chord) (i₁:=31) (m:=64) (i₂:=13) (n:=32) cell30
    cell31))))
    cell32))))))
    (cutX (f:=cert.path.chord) (i₁:=0) (m:=2) (i₂:=1) (n:=2) cell33
    cell34))
    (cutY (f:=cert.path.chord) (i₁:=1) (m:=2) (i₂:=0) (n:=1) (cutX (f:=cert.path.chord) (i₁:=1) (m:=2) (i₂:=0) (n:=2) (cutY (f:=cert.path.chord) (i₁:=2) (m:=4) (i₂:=0) (n:=2) (cutX (f:=cert.path.chord) (i₁:=2) (m:=4) (i₂:=0) (n:=4) (cutY (f:=cert.path.chord) (i₁:=4) (m:=8) (i₂:=0) (n:=4) cell35
    cell36)
    cell37)
    (cutX (f:=cert.path.chord) (i₁:=2) (m:=4) (i₂:=1) (n:=4) (cutY (f:=cert.path.chord) (i₁:=4) (m:=8) (i₂:=1) (n:=4) cell38
    (cutX (f:=cert.path.chord) (i₁:=4) (m:=8) (i₂:=3) (n:=8) (cutY (f:=cert.path.chord) (i₁:=8) (m:=16) (i₂:=3) (n:=8) (cutX (f:=cert.path.chord) (i₁:=8) (m:=16) (i₂:=6) (n:=16) (cutY (f:=cert.path.chord) (i₁:=16) (m:=32) (i₂:=6) (n:=16) cell39
    (cutX (f:=cert.path.chord) (i₁:=16) (m:=32) (i₂:=13) (n:=32) (cutY (f:=cert.path.chord) (i₁:=32) (m:=64) (i₂:=13) (n:=32) cell40
    cell41)
    (cutY (f:=cert.path.chord) (i₁:=33) (m:=64) (i₂:=13) (n:=32) cell42
    cell43)))
    (cutY (f:=cert.path.chord) (i₁:=17) (m:=32) (i₂:=6) (n:=16) cell44
    (cutX (f:=cert.path.chord) (i₁:=17) (m:=32) (i₂:=13) (n:=32) (cutY (f:=cert.path.chord) (i₁:=34) (m:=64) (i₂:=13) (n:=32) cell45
    cell46)
    cell47)))
    cell48)
    (cutY (f:=cert.path.chord) (i₁:=9) (m:=16) (i₂:=3) (n:=8) (cutX (f:=cert.path.chord) (i₁:=9) (m:=16) (i₂:=6) (n:=16) (cutY (f:=cert.path.chord) (i₁:=18) (m:=32) (i₂:=6) (n:=16) cell49
    cell50)
    cell51)
    (cutX (f:=cert.path.chord) (i₁:=9) (m:=16) (i₂:=7) (n:=16) cell52
    (cutY (f:=cert.path.chord) (i₁:=19) (m:=32) (i₂:=7) (n:=16) (cutX (f:=cert.path.chord) (i₁:=19) (m:=32) (i₂:=14) (n:=32) cell53
    (cutY (f:=cert.path.chord) (i₁:=39) (m:=64) (i₂:=14) (n:=32) cell54
    cell55))
    cell56)))))
    (cutY (f:=cert.path.chord) (i₁:=5) (m:=8) (i₂:=1) (n:=4) cell57
    (cutX (f:=cert.path.chord) (i₁:=5) (m:=8) (i₂:=3) (n:=8) (cutY (f:=cert.path.chord) (i₁:=10) (m:=16) (i₂:=3) (n:=8) cell58
    (cutX (f:=cert.path.chord) (i₁:=10) (m:=16) (i₂:=7) (n:=16) (cutY (f:=cert.path.chord) (i₁:=20) (m:=32) (i₂:=7) (n:=16) (cutX (f:=cert.path.chord) (i₁:=20) (m:=32) (i₂:=14) (n:=32) (cutY (f:=cert.path.chord) (i₁:=40) (m:=64) (i₂:=14) (n:=32) cell59
    cell60)
    cell61)
    cell62)
    (cutY (f:=cert.path.chord) (i₁:=21) (m:=32) (i₂:=7) (n:=16) cell63
    cell64)))
    (cutY (f:=cert.path.chord) (i₁:=11) (m:=16) (i₂:=3) (n:=8) cell65
    (cutX (f:=cert.path.chord) (i₁:=11) (m:=16) (i₂:=7) (n:=16) (cutY (f:=cert.path.chord) (i₁:=22) (m:=32) (i₂:=7) (n:=16) cell66
    cell67)
    (cutY (f:=cert.path.chord) (i₁:=23) (m:=32) (i₂:=7) (n:=16) cell68
    cell69)))))))
    (cutY (f:=cert.path.chord) (i₁:=3) (m:=4) (i₂:=0) (n:=2) cell70
    (cutX (f:=cert.path.chord) (i₁:=3) (m:=4) (i₂:=1) (n:=4) (cutY (f:=cert.path.chord) (i₁:=6) (m:=8) (i₂:=1) (n:=4) cell71
    (cutX (f:=cert.path.chord) (i₁:=6) (m:=8) (i₂:=3) (n:=8) (cutY (f:=cert.path.chord) (i₁:=12) (m:=16) (i₂:=3) (n:=8) cell72
    (cutX (f:=cert.path.chord) (i₁:=12) (m:=16) (i₂:=7) (n:=16) (cutY (f:=cert.path.chord) (i₁:=24) (m:=32) (i₂:=7) (n:=16) cell73
    cell74)
    (cutY (f:=cert.path.chord) (i₁:=25) (m:=32) (i₂:=7) (n:=16) cell75
    (cutX (f:=cert.path.chord) (i₁:=25) (m:=32) (i₂:=15) (n:=32) cell76
    (cutY (f:=cert.path.chord) (i₁:=51) (m:=64) (i₂:=15) (n:=32) cell77
    cell78)))))
    (cutY (f:=cert.path.chord) (i₁:=13) (m:=16) (i₂:=3) (n:=8) cell79
    (cutX (f:=cert.path.chord) (i₁:=13) (m:=16) (i₂:=7) (n:=16) (cutY (f:=cert.path.chord) (i₁:=26) (m:=32) (i₂:=7) (n:=16) cell80
    (cutX (f:=cert.path.chord) (i₁:=26) (m:=32) (i₂:=15) (n:=32) (cutY (f:=cert.path.chord) (i₁:=52) (m:=64) (i₂:=15) (n:=32) cell81
    cell82)
    cell83))
    cell84))))
    cell85)))
    (cutX (f:=cert.path.chord) (i₁:=1) (m:=2) (i₂:=1) (n:=2) cell86
    (cutY (f:=cert.path.chord) (i₁:=3) (m:=4) (i₂:=1) (n:=2) (cutX (f:=cert.path.chord) (i₁:=3) (m:=4) (i₂:=2) (n:=4) (cutY (f:=cert.path.chord) (i₁:=6) (m:=8) (i₂:=2) (n:=4) cell87
    cell88)
    (cutY (f:=cert.path.chord) (i₁:=7) (m:=8) (i₂:=2) (n:=4) (cutX (f:=cert.path.chord) (i₁:=7) (m:=8) (i₂:=4) (n:=8) (cutY (f:=cert.path.chord) (i₁:=14) (m:=16) (i₂:=4) (n:=8) (cutX (f:=cert.path.chord) (i₁:=14) (m:=16) (i₂:=8) (n:=16) cell89
    (cutY (f:=cert.path.chord) (i₁:=29) (m:=32) (i₂:=8) (n:=16) cell90
    cell91))
    cell92)
    (cutY (f:=cert.path.chord) (i₁:=15) (m:=16) (i₂:=4) (n:=8) (cutX (f:=cert.path.chord) (i₁:=15) (m:=16) (i₂:=8) (n:=16) (cutY (f:=cert.path.chord) (i₁:=30) (m:=32) (i₂:=8) (n:=16) cell93
    cell94)
    cell95)
    (cutX (f:=cert.path.chord) (i₁:=15) (m:=16) (i₂:=9) (n:=16) cell96
    (cutY (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=9) (n:=16) (cutX (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=18) (n:=32) cell97
    cell98)
    cell99))))
    (cutX (f:=cert.path.chord) (i₁:=7) (m:=8) (i₂:=5) (n:=8) cell100
    (cutY (f:=cert.path.chord) (i₁:=15) (m:=16) (i₂:=5) (n:=8) (cutX (f:=cert.path.chord) (i₁:=15) (m:=16) (i₂:=10) (n:=16) cell101
    (cutY (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=10) (n:=16) (cutX (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=20) (n:=32) cell102
    cell103)
    (cutX (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=21) (n:=32) cell104
    (cutY (f:=cert.path.chord) (i₁:=63) (m:=64) (i₂:=21) (n:=32) (cutX (f:=cert.path.chord) (i₁:=63) (m:=64) (i₂:=42) (n:=64) cell105
    cell106)
    (cutX (f:=cert.path.chord) (i₁:=63) (m:=64) (i₂:=43) (n:=64) cell107
    cell108)))))
    (cutX (f:=cert.path.chord) (i₁:=15) (m:=16) (i₂:=11) (n:=16) cell109
    (cutY (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=11) (n:=16) (cutX (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=22) (n:=32) cell110
    cell111)
    cell112))))))
    (cutX (f:=cert.path.chord) (i₁:=3) (m:=4) (i₂:=3) (n:=4) cell113
    (cutY (f:=cert.path.chord) (i₁:=7) (m:=8) (i₂:=3) (n:=4) (cutX (f:=cert.path.chord) (i₁:=7) (m:=8) (i₂:=6) (n:=8) cell114
    (cutY (f:=cert.path.chord) (i₁:=15) (m:=16) (i₂:=6) (n:=8) (cutX (f:=cert.path.chord) (i₁:=15) (m:=16) (i₂:=12) (n:=16) cell115
    (cutY (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=12) (n:=16) (cutX (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=24) (n:=32) cell116
    (cutY (f:=cert.path.chord) (i₁:=63) (m:=64) (i₂:=24) (n:=32) (cutX (f:=cert.path.chord) (i₁:=63) (m:=64) (i₂:=48) (n:=64) cell117
    cell118)
    (cutX (f:=cert.path.chord) (i₁:=63) (m:=64) (i₂:=49) (n:=64) cell119
    (cutY (f:=cert.path.chord) (i₁:=127) (m:=128) (i₂:=49) (n:=64) (cutX (f:=cert.path.chord) (i₁:=127) (m:=128) (i₂:=98) (n:=128) cell120
    cell121)
    cell122))))
    cell123))
    cell124))
    (cutX (f:=cert.path.chord) (i₁:=7) (m:=8) (i₂:=7) (n:=8) cell125
    (cutY (f:=cert.path.chord) (i₁:=15) (m:=16) (i₂:=7) (n:=8) cell126
    (cutX (f:=cert.path.chord) (i₁:=15) (m:=16) (i₂:=15) (n:=16) cell127
    (cutY (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=15) (n:=16) (cutX (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=30) (n:=32) cell128
    (cutY (f:=cert.path.chord) (i₁:=63) (m:=64) (i₂:=30) (n:=32) (cutX (f:=cert.path.chord) (i₁:=63) (m:=64) (i₂:=60) (n:=64) cell129
    (cutY (f:=cert.path.chord) (i₁:=127) (m:=128) (i₂:=60) (n:=64) cell130
    (cutX (f:=cert.path.chord) (i₁:=127) (m:=128) (i₂:=121) (n:=128) cell131
    (cutY (f:=cert.path.chord) (i₁:=255) (m:=256) (i₂:=121) (n:=128) cell132
    cell133))))
    (cutX (f:=cert.path.chord) (i₁:=63) (m:=64) (i₂:=61) (n:=64) cell134
    (cutY (f:=cert.path.chord) (i₁:=127) (m:=128) (i₂:=61) (n:=64) (cutX (f:=cert.path.chord) (i₁:=127) (m:=128) (i₂:=122) (n:=128) cell135
    cell136)
    cell137))))
    (cutX (f:=cert.path.chord) (i₁:=31) (m:=32) (i₂:=31) (n:=32) cell138
    (cutY (f:=cert.path.chord) (i₁:=63) (m:=64) (i₂:=31) (n:=32) cell139
    (cutX (f:=cert.path.chord) (i₁:=63) (m:=64) (i₂:=63) (n:=64) cell140
    (cutY (f:=cert.path.chord) (i₁:=127) (m:=128) (i₂:=63) (n:=64) (cutX (f:=cert.path.chord) (i₁:=127) (m:=128) (i₂:=126) (n:=128) (cutY (f:=cert.path.chord) (i₁:=254) (m:=256) (i₂:=126) (n:=128) cell141
    (cutX (f:=cert.path.chord) (i₁:=254) (m:=256) (i₂:=253) (n:=256) cell142
    cell143))
    cell144)
    (cutX (f:=cert.path.chord) (i₁:=127) (m:=128) (i₂:=127) (n:=128) (cutY (f:=cert.path.chord) (i₁:=254) (m:=256) (i₂:=127) (n:=128) (cutX (f:=cert.path.chord) (i₁:=254) (m:=256) (i₂:=254) (n:=256) cell145
    cell146)
    cell147)
    cell148)))))))))))))))

end PL01.Family.Coin.Noise.Stamp.C067
