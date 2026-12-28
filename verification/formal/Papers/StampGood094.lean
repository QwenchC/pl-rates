import Papers.StampValues094
import Papers.StampPair094X00
import Papers.StampPair094X01
import Papers.StampPair094X02
import Papers.StampPair094X03
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp.C094
open Curve BoxProof
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
theorem good : cert.path.Good := by
  apply use_boxes
  exact (cutX (f:=cert.path.chord) (i₁:=0) (m:=1) (i₂:=0) (n:=1) (cutY (f:=cert.path.chord) (i₁:=0) (m:=2) (i₂:=0) (n:=1) (cutX (f:=cert.path.chord) (i₁:=0) (m:=2) (i₂:=0) (n:=2) (cutY (f:=cert.path.chord) (i₁:=0) (m:=4) (i₂:=0) (n:=2) (cutX (f:=cert.path.chord) (i₁:=0) (m:=4) (i₂:=0) (n:=4) (cutY (f:=cert.path.chord) (i₁:=0) (m:=8) (i₂:=0) (n:=4) (cutX (f:=cert.path.chord) (i₁:=0) (m:=8) (i₂:=0) (n:=8) cell0
    cell1)
    cell2)
    cell3)
    cell4)
    (cutY (f:=cert.path.chord) (i₁:=1) (m:=4) (i₂:=0) (n:=2) cell5
    cell6))
    (cutX (f:=cert.path.chord) (i₁:=0) (m:=2) (i₂:=1) (n:=2) cell7
    cell8))
    (cutY (f:=cert.path.chord) (i₁:=1) (m:=2) (i₂:=0) (n:=1) (cutX (f:=cert.path.chord) (i₁:=1) (m:=2) (i₂:=0) (n:=2) (cutY (f:=cert.path.chord) (i₁:=2) (m:=4) (i₂:=0) (n:=2) cell9
    cell10)
    (cutY (f:=cert.path.chord) (i₁:=3) (m:=4) (i₂:=0) (n:=2) cell11
    cell12))
    (cutX (f:=cert.path.chord) (i₁:=1) (m:=2) (i₂:=1) (n:=2) (cutY (f:=cert.path.chord) (i₁:=2) (m:=4) (i₂:=1) (n:=2) cell13
    cell14)
    (cutY (f:=cert.path.chord) (i₁:=3) (m:=4) (i₂:=1) (n:=2) cell15
    (cutX (f:=cert.path.chord) (i₁:=3) (m:=4) (i₂:=3) (n:=4) cell16
    (cutY (f:=cert.path.chord) (i₁:=7) (m:=8) (i₂:=3) (n:=4) cell17
    (cutX (f:=cert.path.chord) (i₁:=7) (m:=8) (i₂:=7) (n:=8) (cutY (f:=cert.path.chord) (i₁:=14) (m:=16) (i₂:=7) (n:=8) (cutX (f:=cert.path.chord) (i₁:=14) (m:=16) (i₂:=14) (n:=16) cell18
    (cutY (f:=cert.path.chord) (i₁:=29) (m:=32) (i₂:=14) (n:=16) cell19
    (cutX (f:=cert.path.chord) (i₁:=29) (m:=32) (i₂:=29) (n:=32) cell20
    (cutY (f:=cert.path.chord) (i₁:=59) (m:=64) (i₂:=29) (n:=32) (cutX (f:=cert.path.chord) (i₁:=59) (m:=64) (i₂:=58) (n:=64) cell21
    cell22)
    (cutX (f:=cert.path.chord) (i₁:=59) (m:=64) (i₂:=59) (n:=64) (cutY (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=59) (n:=64) cell23
    (cutX (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=119) (n:=128) cell24
    cell25))
    cell26)))))
    (cutX (f:=cert.path.chord) (i₁:=14) (m:=16) (i₂:=15) (n:=16) cell27
    (cutY (f:=cert.path.chord) (i₁:=29) (m:=32) (i₂:=15) (n:=16) (cutX (f:=cert.path.chord) (i₁:=29) (m:=32) (i₂:=30) (n:=32) cell28
    (cutY (f:=cert.path.chord) (i₁:=59) (m:=64) (i₂:=30) (n:=32) (cutX (f:=cert.path.chord) (i₁:=59) (m:=64) (i₂:=60) (n:=64) (cutY (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=60) (n:=64) (cutX (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=120) (n:=128) cell29
    cell30)
    (cutX (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=121) (n:=128) cell31
    cell32))
    cell33)
    (cutX (f:=cert.path.chord) (i₁:=59) (m:=64) (i₂:=61) (n:=64) (cutY (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=61) (n:=64) (cutX (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=122) (n:=128) cell34
    cell35)
    (cutX (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=123) (n:=128) cell36
    cell37))
    cell38)))
    (cutX (f:=cert.path.chord) (i₁:=29) (m:=32) (i₂:=31) (n:=32) cell39
    (cutY (f:=cert.path.chord) (i₁:=59) (m:=64) (i₂:=31) (n:=32) (cutX (f:=cert.path.chord) (i₁:=59) (m:=64) (i₂:=62) (n:=64) (cutY (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=62) (n:=64) (cutX (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=124) (n:=128) (cutY (f:=cert.path.chord) (i₁:=236) (m:=256) (i₂:=124) (n:=128) cell40
    (cutX (f:=cert.path.chord) (i₁:=236) (m:=256) (i₂:=249) (n:=256) cell41
    cell42))
    cell43)
    (cutX (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=125) (n:=128) cell44
    cell45))
    cell46)
    (cutX (f:=cert.path.chord) (i₁:=59) (m:=64) (i₂:=63) (n:=64) (cutY (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=63) (n:=64) (cutX (f:=cert.path.chord) (i₁:=118) (m:=128) (i₂:=126) (n:=128) cell47
    cell48)
    cell49)
    cell50))))))
    (cutY (f:=cert.path.chord) (i₁:=15) (m:=16) (i₂:=7) (n:=8) cell51
    cell52))))))))

end PL01.Family.Coin.Noise.Stamp.C094
