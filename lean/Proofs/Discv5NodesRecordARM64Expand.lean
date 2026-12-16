import Proofs.Discv5NodesRecordARM64Length

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

def writePC (s : State) (r : BitVec 5) (x pc : Address) :=
  (s.writeReg64 (.gpr r) x).setPC pc

theorem AfterCursor.reg {initial s : State} {i j : Site} (entry : SaveEntry initial)
    (cursor : AfterCursor initial i s) (r : BitVec 5) (x : Address)
    (op : (program initial.pc).evalInst instructions[i.val]! s =
      (s.writeReg64 (.gpr r) x).advancePC)
    (obs : observe s instructions[i.val]! = ⟨s.pc,none,none⟩)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let t := writePC s r x (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [mark initial.pc i] t ∧ AfterCursor initial j t := by
  have eff : (program initial.pc).evalInst instructions[i.val]! s =
      writePC s r x (sitePC initial.pc j) := by
    rw [op]
    change writePC s r x (s.pc+4#64) = _
    rw [cursor.pc,site_edge _ i j _ edge]
  exact ⟨cursor.instruction entry eff (by rw [obs,cursor.pc]; rfl),rfl,cursor.live,cursor.saved,cursor.sp⟩

def longTrace (base : Address) :=
  [mark base 18,mark base 19,mark base 20,mark base 21,mark base 22]

def expanded (s : State) (base n : Address) :=
  let z := BitVec.ofNat 64 (countLeadingZeros n)
  let a := writePC s 9 z (sitePC base 19)
  let b := writePC a 10 71#64 (sitePC base 20)
  let c := writePC b 9 (71#64-z) (sitePC base 21)
  let d := writePC c 9 ((71#64-z) >>> 3) (sitePC base 22)
  writePC d 23 (BitVec.ofNat 64 (prefixWidth n)) (sitePC base 23)

theorem expand_run {initial s : State} {n : Address} (entry : SaveEntry initial)
    (cursor : AfterCursor initial 18 s) (data : s.readReg64 (.gpr 11) = n)
    (long : 55 < n.toNat) :
    Replay initial.pc (continuation initial) s (longTrace initial.pc) (expanded s initial.pc n) ∧
    AfterCursor initial 23 (expanded s initial.pc n) := by
  let z := BitVec.ofNat 64 (countLeadingZeros n)
  let a := writePC s 9 z (sitePC initial.pc 19)
  let b := writePC a 10 71#64 (sitePC initial.pc 20)
  let c := writePC b 9 (71#64-z) (sitePC initial.pc 21)
  let d := writePC c 9 ((71#64-z) >>> 3) (sitePC initial.pc 22)
  obtain ⟨r18,ca⟩ := cursor.reg (j := 19) entry 9 z (by
    change (s.writeReg64 (.gpr 9) (BitVec.ofNat 64 (countLeadingZeros (s.readReg64 (.gpr 11))))).advancePC = _
    rw [data]) rfl rfl
  change AfterCursor initial 19 a at ca
  obtain ⟨r19,cb⟩ := ca.reg (j := 20) entry 10 71#64 rfl rfl rfl
  change AfterCursor initial 20 b at cb
  obtain ⟨r20,cc⟩ := cb.reg (j := 21) entry 9 (71#64-z) (by
    exact Action.ARM64.sub_gpr initial.pc b (.gpr 9) (.gpr 10) (.gpr 9)) rfl rfl
  change AfterCursor initial 21 c at cc
  obtain ⟨r21,cd⟩ := cc.reg (j := 22) entry 9 ((71#64-z) >>> 3) rfl rfl rfl
  change AfterCursor initial 22 d at cd
  obtain ⟨r22,ce⟩ := cd.reg (j := 23) entry 23 (BitVec.ofNat 64 (prefixWidth n)) (by
    change (d.writeReg64 (.gpr 23) (evalAddSub .W64 .ADD ((71#64-z) >>> 3) 1#64 none).1).advancePC = _
    rw [RLPHeader.ARM64.add64,← width n long]) rfl rfl
  exact ⟨r18.append (r19.append (r20.append (r21.append r22))),ce⟩

end Discv5.NodesRecord.ARM64
