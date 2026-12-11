import Proofs.Discv5NodeAddRISCV64CopyPrepare
import Proofs.Discv5NodeAddRISCV64Slot

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem subregion {r : Region} (valid : r.Valid) {off length : Nat} (fit : off + length ≤ r.size)
    (starts : off < r.size) :
    let sub : Region := ⟨r.base + BitVec.ofNat 64 off,length⟩
    sub.Valid ∧ ∀ a, sub.Contains a → r.Contains a := by
  change r.base.toNat + r.size ≤ 2^64 at valid
  have baseNat : (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat + off := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off < 2^64 by omega),
      Nat.mod_eq_of_lt (show r.base.toNat + off < 2^64 by omega)]
  constructor
  · change (r.base + BitVec.ofNat 64 off).toNat + length ≤ 2^64
    omega
  · intro a inside
    change (r.base + BitVec.ofNat 64 off).toNat ≤ a.toNat ∧
      a.toNat < (r.base + BitVec.ofNat 64 off).toNat + length at inside
    change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size
    omega

private theorem input_bytes_at (layout : Discv5.Copy.RISCV64.Placement) (s : Machine)
    (n : Nat) (source : Address) {i : Nat} (fit : i < n) :
    (Discv5.Copy.RISCV64.inputBytes layout s n source)[i]? =
      some (Discv5.Copy.RISCV64.virtualMemory layout s (source + BitVec.ofNat 64 i)) := by
  induction n generalizing source i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Discv5.Copy.RISCV64.inputBytes]
    | succ i =>
      simp only [Discv5.Copy.RISCV64.inputBytes,List.getElem?_cons_succ]
      rw [ih _ (show i < n by omega),BitVec.add_assoc,
        show (1#64 : Address) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      rw [Nat.add_comm]

theorem copy_bytes {p : Placement} {s t : Machine} {dst src : Address} {size : Nat}
    (same : Discv5.Copy.RISCV64.inputBytes (copyPlacement p) t size dst =
      Discv5.Copy.RISCV64.inputBytes (copyPlacement p) s size src) :
    ∀ i < size, (view p t).byteAt (dst + BitVec.ofNat 64 i) =
      (view p s).byteAt (src + BitVec.ofNat 64 i) := by
  intro i fit
  have atIndex := congrArg (fun bytes : List (BitVec 8) => bytes[i]?) same
  dsimp only at atIndex
  rw [input_bytes_at _ _ _ _ fit,input_bytes_at _ _ _ _ fit] at atIndex
  exact Option.some.inj atIndex

def CopyPhase.output (phase : CopyPhase) (slot : Address) : Region :=
  ⟨slot + phase.offset,(phase.length.signExtend 64).toNat⟩

def CopyPhase.input (phase : CopyPhase) (s : Machine) : Region :=
  ⟨phase.source s,(phase.length.signExtend 64).toNat⟩

theorem copy_phase_loans {p : Placement} {s : Machine} {base : Address} {i : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (fit : i < 442) (phase : CopyPhase) :
    let o := phase.output (slotAddress (tableView p s) i)
    let r := phase.input s
    o.Valid ∧ r.Valid ∧
    (∀ a, o.Contains a → Writable p s a) ∧
    (∀ a, r.Contains a → Readable p s a) ∧
    r.Disjoint o ∧ (childCode base .copy).Disjoint o := by
  let slot := slotAddress (tableView p s) i
  let o := phase.output slot
  let r := phase.input s
  obtain ⟨fullValid,_,_,fullTable⟩ := slot_region entry fit
  have full : o.Valid ∧ ∀ a, o.Contains a → (tableLoan p s).Contains a := by
    have part : o.Valid ∧ ∀ a, o.Contains a → (⟨slot,448⟩ : Region).Contains a := by
      cases phase
      · simpa only [o,CopyPhase.output,CopyPhase.offset,CopyPhase.length] using
          subregion fullValid (off := 0) (length := 32) (by dsimp only [enrInput]; decide) (by dsimp only [enrInput]; decide)
      · exact subregion fullValid (off := 32) (length := 33) (by dsimp only [enrInput]; decide) (by dsimp only [enrInput]; decide)
      · exact subregion fullValid (off := 72) (length := 32) (by dsimp only [enrInput]; decide) (by dsimp only [enrInput]; decide)
    exact ⟨part.1,fun a owned => fullTable a (part.2 a owned)⟩
  have loan : r.Valid ∧ ∀ a, r.Contains a → (enrInput s).Contains a ∨ (stack s).Contains a := by
    have valid := entry.readValid (enrInput s) (by simp [readRegions])
    cases phase
    · have part := subregion valid (off := 0) (length := 32) (by dsimp only [enrInput]; decide) (by dsimp only [enrInput]; decide)
      have eq : r = ⟨enrBase s + BitVec.ofNat 64 0,32⟩ := by
        unfold r CopyPhase.input CopyPhase.source CopyPhase.length
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
        rfl
      rw [eq]
      exact ⟨part.1,fun a own => .inl (part.2 a own)⟩
    · have part := subregion valid (off := 32) (length := 33) (by dsimp only [enrInput]; decide) (by dsimp only [enrInput]; decide)
      exact ⟨part.1,fun a own => .inl (part.2 a own)⟩
    · have part := endpoint_buffer_geometry entry
      exact ⟨part.1,fun a own => .inr (part.2.2 a own)⟩
  refine ⟨full.1,loan.1,fun a h => ⟨tableLoan p s,by simp [writeRegions],full.2 a h⟩,?_,?_,?_⟩
  · intro a inside
    rcases loan.2 a inside with enr | onStack
    · exact ⟨enrInput s,by simp [readRegions],enr⟩
    · exact ⟨stack s,by simp [readRegions],onStack⟩
  · intro a input out
    rcases loan.2 a input with enr | onStack
    · exact entry.outputApart (tableLoan p s) (by simp) (enrInput s) (by simp) a (full.2 a out) enr
    · exact entry.outputApart (tableLoan p s) (by simp) (stack s) (by simp) a (full.2 a out) onStack
  · intro a code out
    exact entry.outputApart (tableLoan p s) (by simp) (childCode base .copy) (by simp [codeRegions]) a (full.2 a out) code

def fixedCopyTrace (base : Address) (phase : CopyPhase) (slot source : Address) :
    List Discv5.Bucket.RISCV64.Access :=
  copyPrepareTrace base phase ++
    (Discv5.Copy.RISCV64.publicTrace (childPC base .copy) (phase.output slot).size
      (phase.output slot).base source).map copyAccess

theorem copy_phase {p : Placement} {s t : Machine} {base : Address} {i : Nat} {phase : CopyPhase}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (fit : i < 442)
    (pc : t.regs.get? .PC = some (base + BitVec.ofNat 64 phase.start))
    (slotReg : t.regs.get? .x19 = some (slotAddress (tableView p s) i))
    (enrReg : t.regs.get? .x9 = some (enrBase s)) (sp : t.regs.get? .x2 = some (localStack s).base) :
    let output := phase.output (slotAddress (tableView p s) i)
    ∃ v trace, Replay base (continuation s) t trace v ∧ trace.length ≤ 237 ∧ Frame p s v ∧
      v.regs.get? .PC = some (resumePC base phase.callOffset) ∧
      (∀ j < output.size, (view p v).byteAt (output.base + BitVec.ofNat 64 j) =
        (view p t).byteAt (phase.source s + BitVec.ofNat 64 j)) ∧
      (∀ physical, (∀ j < output.size, physical ≠ (p.physical (output.base + BitVec.ofNat 64 j)).toNat) →
        v.mem[physical]? = t.mem[physical]?) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 → v.regs.get? r = t.regs.get? r) ∧
      (SafeReplay p s base t trace v ∧ PeerReplay p s base t trace v) ∧
      trace = fixedCopyTrace base phase (slotAddress (tableView p s) i) (phase.source s) := by
  obtain ⟨u,_,⟨setup,peer⟩,setupLen,ready,child,ra,ptr,source,len,memory,fixed,setupTrace⟩ :=
    copy_prepared entry frame pc slotReg enrReg sp
  have output : Discv5.Copy.RISCV64.output u = phase.output (slotAddress (tableView p s) i) := by
    unfold Discv5.Copy.RISCV64.output Discv5.Copy.RISCV64.pointer Discv5.Copy.RISCV64.count CopyPhase.output
    rw [ptr,len]
    rfl
  have input : Discv5.Copy.RISCV64.input u = phase.input s := by
    unfold Discv5.Copy.RISCV64.input Discv5.Copy.RISCV64.sourcePointer Discv5.Copy.RISCV64.count CopyPhase.input
    rw [source,len]
    rfl
  obtain ⟨outValid,inValid,outputGrant,inputGrant,apart,codeApart⟩ := copy_phase_loans entry fit phase
  rw [← output] at outValid outputGrant apart codeApart
  rw [← input] at inValid inputGrant apart
  have readyEntry := copy_entry entry ready child ra (by cases phase <;> decide) (by cases phase <;> decide)
    ((fixed .x2 (by simp)).trans sp)
    (show u.regs.get? .x10 = some (Discv5.Copy.RISCV64.pointer u) by rw [Discv5.Copy.RISCV64.pointer,ptr]; rfl)
    (show u.regs.get? .x11 = some (Discv5.Copy.RISCV64.sourcePointer u) by rw [Discv5.Copy.RISCV64.sourcePointer,source]; rfl)
    (show u.regs.get? .x12 = some (Discv5.Copy.RISCV64.count u) by rw [Discv5.Copy.RISCV64.count,len]; rfl)
    inValid outValid inputGrant outputGrant apart codeApart
  obtain ⟨v,_,copied,after,childLength,ret,kept,bytes,outside,certificate,copyExact⟩ :=
    copy_run entry ready readyEntry ra ((fixed .x2 (by simp)).trans sp) inputGrant outputGrant
  have sourceEq : Discv5.Copy.RISCV64.sourcePointer u = phase.source s := by
    rw [Discv5.Copy.RISCV64.sourcePointer,source]; rfl
  have maps : view p u = view p t := by unfold view; rw [memory]
  refine ⟨v,_,setup.replay.append copied,?_,after,ret,?_,?_,?_,⟨setup.append certificate.1,peer.append certificate.2⟩,?_⟩
  · rw [List.length_append,setupLen,childLength,output]
    cases phase
    · change 230 ≤ 237
      decide
    · change 237 ≤ 237
      decide
    · change 230 ≤ 237
      decide
  · intro j width
    have copiedBytes := copy_bytes bytes j (show j < (Discv5.Copy.RISCV64.output u).size by rw [output]; exact width)
    rw [show Discv5.Copy.RISCV64.pointer u = (Discv5.Copy.RISCV64.output u).base from rfl,output,sourceEq,maps] at copiedBytes
    exact copiedBytes
  · intro physical denied
    refine (outside physical ?_).trans (by rw [memory])
    rintro ⟨j,width,aliases⟩
    rw [show Discv5.Copy.RISCV64.pointer u = (Discv5.Copy.RISCV64.output u).base from rfl,output] at aliases
    rw [output] at width
    exact denied j width aliases
  · intro r equal
    have stays : Discv5.Copy.RISCV64.WritableRegister r = false := by
      rcases equal with rfl | rfl | rfl | rfl <;> rfl
    exact (kept.protectedRegisters r stays).trans (fixed r equal)

  · unfold fixedCopyTrace
    rw [setupTrace,copyExact,sourceEq]
    change _ ++ (Discv5.Copy.RISCV64.publicTrace _ (Discv5.Copy.RISCV64.output u).size
      (Discv5.Copy.RISCV64.output u).base (phase.source s)).map copyAccess = _
    rw [output]

end Discv5.NodeAdd.RISCV64
