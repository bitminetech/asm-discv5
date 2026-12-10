import Proofs.Discv5ShellCloseARM64MacOSPeerMemory

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ENREndpoint.ARM64 (read32_same read64_same canRead_same)
open Discv5.ShellNow.ARM64.System (enterInstructions leaveInstructions)
open Discv5.Bucket.ARM64 (saveOrder)

set_option maxRecDepth 7500
set_option maxHeartbeats 3500000

def Commutes (i : Instr) : Prop :=
  ∀ base s a b,
    (∀ p n, (p,n) ∈ (observe s i).reads → Away p a n) →
    (∀ p n, (p,n) ∈ (observe s i).writes → Away p a n) →
    (program base).evalInst i (patch s a b) = patch ((program base).evalInst i s) a b

private theorem ldrPeer (rt : Reg) (mode : AddrMode) : Commutes (.ldr .W64 .X64 false rt mode) := by
  intro base s a b readable _
  let p := (evalAddrMode s mode).1
  let wb := (evalAddrMode s mode).2
  have bytes := cellsPatch s a p b 8 (readable p 8 (by simp [observe, p]))
  have perm := canRead_same p 8 bytes
  have val := read64_same p bytes
  have same : checkAddrSPAligned (patch s a b) mode = checkAddrSPAligned s mode := by cases mode <;> rfl
  change (if !checkAddrSPAligned (patch s a b) mode then _ else _) =
    patch (if !checkAddrSPAligned s mode then _ else _) a b
  rw [same]
  split
  · rfl
  · change (if !(patch s a b).mem.canRead p 8 then _ else _) =
      patch (if !s.mem.canRead p 8 then _ else _) a b
    rw [perm]
    split
    · rfl
    · change (((match wb with
          | some (r,v) => (patch s a b).writeReg64 r v
          | none => patch s a b).writeReg64 rt ((patch s a b).mem.read64 p)).advancePC) =
        patch (((match wb with
          | some (r,v) => s.writeReg64 r v
          | none => s).writeReg64 rt (s.mem.read64 p)).advancePC) a b
      rw [val]
      cases wb <;> rfl

private theorem literalPeer (rt : Reg) (off : Address) : Commutes (.ldrLit .W32 false rt off) := by
  intro base s a b readable _
  let p := s.pc + off
  have bytes := cellsPatch s a p b 4 (readable p 4 (by simp [observe, p]))
  have perm := canRead_same p 4 bytes
  have val := read32_same p bytes
  change (if !(patch s a b).mem.canRead p 4 then _ else _) =
    patch (if !s.mem.canRead p 4 then _ else _) a b
  rw [perm]
  split
  · rfl
  · change (((patch s a b).writeReg .W32 rt ((patch s a b).mem.read32 p |>.zeroExtend 64)).advancePC) =
      patch ((s.writeReg .W32 rt ((s.mem.read32 p).zeroExtend 64)).advancePC) a b
    rw [val]
    rfl

private theorem stpPeer (rt1 rt2 : Reg) (mode : AddrMode) : Commutes (.stp .W64 rt1 rt2 mode) := by
  intro base s a b _ writable
  let p := (evalAddrMode s mode).1
  let wb := (evalAddrMode s mode).2
  have away := writable p 16 (by simp [observe, p])
  let q := p+8#64
  have same : checkAddrSPAligned (patch s a b) mode = checkAddrSPAligned s mode := by cases mode <;> rfl
  have canWrite (addr : Address) : (patch s a b).mem.canWrite addr 8 = s.mem.canWrite addr 8 :=
    permPatch s a addr b _ _
  have writes :
      (((s.mem.write8 a b).write64 p (s.readReg64 rt1)).write64 q (s.readReg64 rt2)) =
      (((s.mem.write64 p (s.readReg64 rt1)).write64 q (s.readReg64 rt2)).write8 a b) := by
    rw [storePatch s a p b _ (awayFirst away)]
    exact storePatch (s.setMem (s.mem.write64 p (s.readReg64 rt1))) a q b _ (awaySecond away)
  change (if !checkAddrSPAligned (patch s a b) mode then _ else _) =
    patch (if !checkAddrSPAligned s mode then _ else _) a b
  rw [same]
  split
  · rfl
  · change (if !((patch s a b).mem.canWrite p 8 && (patch s a b).mem.canWrite q 8) then _ else _) =
      patch (if !(s.mem.canWrite p 8 && s.mem.canWrite q 8) then _ else _) a b
    rw [canWrite p, canWrite q]
    split
    · rfl
    · let l := s.setMem (((s.mem.write8 a b).write64 p (s.readReg64 rt1)).write64 q (s.readReg64 rt2))
      let r := s.setMem ((s.mem.write64 p (s.readReg64 rt1)).write64 q (s.readReg64 rt2))
      change (match wb with | some (t,v) => l.writeReg64 t v | none => l).advancePC =
        patch ((match wb with | some (t,v) => r.writeReg64 t v | none => r).advancePC) a b
      have eq : l = patch r a b := congrArg s.setMem writes
      rw [eq]
      cases wb <;> rfl

private theorem strPeer (rt : Reg) (mode : AddrMode) : Commutes (.str .X64 rt mode) := by
  intro base s a b _ writable
  let p := (evalAddrMode s mode).1
  let wb := (evalAddrMode s mode).2
  have away := writable p 8 (by simp [observe, p])
  have same : checkAddrSPAligned (patch s a b) mode = checkAddrSPAligned s mode := by cases mode <;> rfl
  have canWrite : (patch s a b).mem.canWrite p 8 = s.mem.canWrite p 8 := permPatch s a p b _ _
  change (if !checkAddrSPAligned (patch s a b) mode then _ else _) =
    patch (if !checkAddrSPAligned s mode then _ else _) a b
  rw [same]
  split
  · rfl
  · change (if !(patch s a b).mem.canWrite p 8 then _ else _) = patch (if !s.mem.canWrite p 8 then _ else _) a b
    rw [canWrite]
    split
    · rfl
    · let l := s.setMem ((s.mem.write8 a b).write64 p (s.readReg64 rt))
      let r := s.setMem (s.mem.write64 p (s.readReg64 rt))
      change (match wb with | some (t,v) => l.writeReg64 t v | none => l).advancePC =
        patch ((match wb with | some (t,v) => r.writeReg64 t v | none => r).advancePC) a b
      have eq : l = patch r a b := congrArg s.setMem (storePatch s a p b _ away)
      rw [eq]
      cases wb <;> rfl

private theorem ldpPeer (rt1 rt2 : Reg) (mode : AddrMode) : Commutes (.ldp .W64 false rt1 rt2 mode) := by
  intro base s a b readable _
  let p := (evalAddrMode s mode).1
  let wb := (evalAddrMode s mode).2
  let q := p+8#64
  have away := readable p 16 (by simp [observe, p])
  have first := cellsPatch s a p b 8 (awayFirst away)
  have second := cellsPatch s a q b 8 (awaySecond away)
  have same : checkAddrSPAligned (patch s a b) mode = checkAddrSPAligned s mode := by cases mode <;> rfl
  change (if !checkAddrSPAligned (patch s a b) mode then _ else _) =
    patch (if !checkAddrSPAligned s mode then _ else _) a b
  rw [same]
  split
  · rfl
  · change (if !((patch s a b).mem.canRead p 8 && (patch s a b).mem.canRead q 8) then _ else _) =
      patch (if !(s.mem.canRead p 8 && s.mem.canRead q 8) then _ else _) a b
    rw [canRead_same p 8 first, canRead_same q 8 second]
    split
    · rfl
    · change (((match wb with
          | some (r,v) => (patch s a b).writeReg64 r v
          | none => patch s a b).writeReg64 rt1 ((patch s a b).mem.read64 p)).writeReg64 rt2
              ((patch s a b).mem.read64 q)).advancePC =
        patch ((((match wb with
          | some (r,v) => s.writeReg64 r v
          | none => s).writeReg64 rt1 (s.mem.read64 p)).writeReg64 rt2 (s.mem.read64 q)).advancePC) a b
      rw [read64_same p first, read64_same q second]
      cases wb <;> rfl

private theorem addPeer (op : AddSubOp) (rd rn : Reg) (imm : BitVec 12) :
    Commutes (.addSubImm .W64 op rd rn imm false) := by
  intro base s a b _ _
  let effect := evalAddSub .W64 op (s.readReg64 rn) (imm.zeroExtend 64) none
  change (match effect.2 with
      | some ps => ((patch s a b).writeReg64 rd effect.1).setPState ps
      | none => (patch s a b).writeReg64 rd effect.1).advancePC =
    patch ((match effect.2 with
      | some ps => (s.writeReg64 rd effect.1).setPState ps
      | none => s.writeReg64 rd effect.1).advancePC) a b
  cases effect.2 <;> rfl

private theorem logicalPeer (rd rn rm : Reg) :
    Commutes (.logicalShift .W64 .ORR rd rn rm .LSL 0) := by
  intro base s a b _ _
  let effect := evalLogical .W64 .ORR (s.readReg64 rn) (shiftVal .W64 (s.readReg64 rm) .LSL 0) s.pstate
  change (match effect.2 with
      | some ps => ((patch s a b).writeReg64 rd effect.1).setPState ps
      | none => (patch s a b).writeReg64 rd effect.1).advancePC =
    patch ((match effect.2 with
      | some ps => (s.writeReg64 rd effect.1).setPState ps
      | none => s.writeReg64 rd effect.1).advancePC) a b
  cases effect.2 <;> rfl

private theorem widePeer (op : MoveWideOp) (r : Reg) (imm : BitVec 16) (hw : Nat) :
    Commutes (.moveWide .W64 op r imm hw) := by
  intro base s a b _ _
  cases op <;> rfl

private theorem adrPeer (r : Reg) (off : Address) : Commutes (.adr true r off) :=
  fun _ _ _ _ _ _ => rfl

private theorem branchPeer (off : Address) : Commutes (.b off) :=
  fun _ _ _ _ _ _ => rfl

private theorem branchLinkPeer (off : Address) : Commutes (.bl off) :=
  fun _ _ _ _ _ _ => rfl

private theorem branchRegPeer (r : Reg) : Commutes (.br r) :=
  fun _ _ _ _ _ _ => rfl

private theorem returnPeer (r : Reg) : Commutes (.ret r) :=
  fun _ _ _ _ _ _ => rfl

private theorem condPeer (off : Address) : Commutes (.bCond .EQ off) := by
  intro base s a b _ _
  change (if s.pstate.z then _ else _) = patch (if s.pstate.z then _ else _) a b
  split <;> rfl

def allInstructions : List Instr := instructions ++ stubInstructions ++ helperInstructions ++ commonInstructions

theorem evalPatch (i : Instr) (member : i ∈ allInstructions) : Commutes i := by
  simp only [allInstructions, instructions, enterInstructions, leaveInstructions, stubInstructions,
    helperInstructions, commonInstructions, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stpPeer _ _ _
  · exact addPeer _ _ _ _
  · exact stpPeer _ _ _
  · exact stpPeer _ _ _
  · exact stpPeer _ _ _
  · exact logicalPeer _ _ _
  · exact ldrPeer _ _
  · exact addPeer _ _ _ _
  · exact condPeer _
  · exact branchLinkPeer _
  · exact widePeer _ _ _ _
  · exact strPeer _ _
  · exact widePeer _ _ _ _
  · exact ldpPeer _ _ _
  · exact ldpPeer _ _ _
  · exact ldpPeer _ _ _
  · exact ldpPeer _ _ _
  · exact returnPeer _
  · exact adrPeer _ _
  · exact ldrPeer _ _
  · exact branchRegPeer _
  · exact literalPeer _ _
  · exact branchPeer _
  · exact adrPeer _ _
  · exact addPeer _ _ _ _
  · exact stpPeer _ _ _
  · exact adrPeer _ _
  · exact ldrPeer _ _
  · exact branchRegPeer _

end Discv5.ShellClose.ARM64.MacOS
