import Proofs.Discv5SessionPutRISCV64PatchEntry
import Proofs.Discv5SessionPutRISCV64Memory

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement view patchWord)
open Discv5.SessionFind.RISCV64 (executeScalar)
open Discv5.StoreBE.RISCV64 (patchRAM)

def patchResult {E A : Type} (phys : Address) (value : BitVec 8) :
    EStateM.Result E Machine A → EStateM.Result E Machine A
  | .ok a state => .ok a (patchRAM state phys value)
  | .error e state => .error e (patchRAM state phys value)

def PatchCommuting {E A : Type} (action : EStateM E Machine A) : Prop :=
  ∀ s phys value, action.run (patchRAM s phys value) = patchResult phys value (action.run s)

theorem commuting_pure {E A : Type} (a : A) : PatchCommuting (pure a : EStateM E Machine A) :=
  fun _ _ _ => rfl

theorem commuting_bind {E A B : Type} {action : EStateM E Machine A}
    {continuation : A → EStateM E Machine B}
    (first : PatchCommuting action) (second : ∀ a, PatchCommuting (continuation a)) :
    PatchCommuting (action >>= continuation) := by
  intro s phys value
  have bind (m : Machine) : (action >>= continuation).run m =
      match action.run m with
      | .ok a u => (continuation a).run u
      | .error err u => .error err u := by
    simp only [EStateM.run, Bind.bind, EStateM.bind]
    cases action m <;> rfl
  rw [bind, bind]
  rw [first s phys value]
  cases action.run s with
  | ok a u => exact second a u phys value
  | error => rfl

theorem commuting_read (r : Register) : PatchCommuting (readReg r : SailM (RegisterType r)) := by
  intro s phys value
  have run (m : Machine) : (readReg r : SailM (RegisterType r)).run m =
      match m.regs.get? r with
      | some x => .ok x m
      | none => .error .Unreachable m := by
    unfold LeanRV64D.readReg PreSail.readReg
    simp only [EStateM.run, Bind.bind, EStateM.bind]
    have getMachine : (get : SailM Machine) m = .ok m m := rfl
    rw [getMachine]
    simp only
    cases m.regs.get? r <;> rfl
  rw [run, run]
  change (match s.regs.get? r with
    | some a => EStateM.Result.ok a (patchRAM s phys value)
    | none => EStateM.Result.error Sail.Error.Unreachable (patchRAM s phys value)) = _
  split <;> rfl

theorem commuting_write (r : Register) (data : RegisterType r) :
    PatchCommuting (writeReg r data : SailM PUnit) := by
  intro s phys value
  rfl

theorem commuting_read_x (r : regidx) : PatchCommuting (rX_bits r) := by
  cases r with
  | Regidx i =>
    unfold rX_bits rX
    apply commuting_bind
    · split <;> first | exact commuting_pure _ | exact commuting_read _
    · intro x
      exact commuting_pure _

private theorem commuting_callback (r : regidx) (data : BitVec 64) :
    PatchCommuting (xreg_write_callback r data) := by
  unfold xreg_write_callback
  apply commuting_bind
  · unfold reg_name_forwards
    cases r
    split <;> exact commuting_pure _
  · intro _
    exact commuting_pure _

theorem commuting_write_x (r : regidx) (data : BitVec 64) :
    PatchCommuting (wX_bits r data) := by
  cases r with
  | Regidx i =>
    simp only [wX_bits]
    generalize (Sail.BitVec.toNatInt i).toNat = n
    unfold wX
    dsimp only
    split <;> apply commuting_bind
    all_goals first | (exact commuting_pure _) | (exact commuting_write _ _) |
      (intro _; split; exact commuting_callback _ _; exact commuting_pure _)

theorem commuting_immediate (imm : BitVec 12) (rs rd : regidx) (op : iop) :
    PatchCommuting (execute_ITYPE imm rs rd op) := by
  cases op <;> unfold execute_ITYPE <;>
    repeat' first | exact commuting_pure _ | exact commuting_read_x _ |
      exact commuting_write_x _ _ | apply commuting_bind | intro

theorem commuting_register (rs rt rd : regidx) (op : rop) :
    PatchCommuting (execute_RTYPE rs rt rd op) := by
  cases op <;> unfold execute_RTYPE <;>
    repeat' first | exact commuting_pure _ | exact commuting_read_x _ |
      exact commuting_write_x _ _ | apply commuting_bind | intro

theorem commuting_upper (imm : BitVec 20) (rd : regidx) (op : uop) :
    PatchCommuting (execute_UTYPE imm rd op) := by
  cases op <;> unfold execute_UTYPE <;>
    repeat' first | exact commuting_pure _ | exact commuting_read _ |
      exact commuting_write_x _ _ | apply commuting_bind | intro

theorem commuting_shift (amount : BitVec 6) (rs rd : regidx) (op : sop) :
    PatchCommuting (execute_SHIFTIOP amount rs rd op) := by
  cases op <;> unfold execute_SHIFTIOP <;>
    repeat' first | exact commuting_pure _ | exact commuting_read_x _ |
      exact commuting_write_x _ _ | apply commuting_bind | intro

theorem commuting_pc : PatchCommuting (get_arch_pc ()) := commuting_read _

theorem commuting_next_pc (pc : Address) : PatchCommuting (set_next_pc pc) := by
  unfold set_next_pc
  exact commuting_bind (commuting_write _ _) (fun _ => commuting_pure _)

theorem commuting_tick : PatchCommuting (tick_pc ()) := by
  unfold tick_pc
  repeat' first | exact commuting_pure _ | exact commuting_read _ |
    exact commuting_write _ _ | apply commuting_bind | intro

theorem patch_execution {E A : Type} {action : EStateM E Machine A} {s t : Machine}
    {a : A} (agrees : PatchCommuting action) (effect : action.run s = .ok a t)
    (phys : Address) (value : BitVec 8) :
    action.run (patchRAM s phys value) = .ok a (patchRAM t phys value) := by
  rw [agrees, effect]
  rfl

theorem ObserveFrame.patch_peer {p : Placement} {s t : Machine} {base phys : Address}
    (entry : Entry p s base) (frame : ObserveFrame p s t) (peer : Peer p s base phys) (value : BitVec 8) :
    ObserveFrame p (patchRAM s phys value) (patchRAM t phys value) := by
  refine ⟨⟨?_, ?_⟩, ?_, frame.present⟩
  · exact ⟨frame.1.1.registers, frame.1.1.tags, frame.1.1.effects, frame.1.1.cycles, frame.1.1.nondeterminism⟩
  · constructor
    case present =>
      intro index mapped
      by_cases eq : index = phys
      · subst index
        rw [Discv5.Copy.RISCV64.patchRAM_at]
        rfl
      · have ne := fun h => eq (BitVec.eq_of_toNat_eq h)
        rw [Discv5.Copy.RISCV64.patchRAM_outside _ _ _ _ ne] at mapped ⊢
        exact frame.1.2.present index mapped
    intro index outside
    have patchOutside : index.toNat ≠ phys.toNat := by
      intro eq
      exact outside ((BitVec.eq_of_toNat_eq eq).symm ▸ peer.ordinary)
    rw [Discv5.Copy.RISCV64.patchRAM_outside _ _ _ _ patchOutside,
      Discv5.Copy.RISCV64.patchRAM_outside _ _ _ _ patchOutside]
    exact frame.1.2 index outside
  · intro address outside
    by_cases eq : address = phys
    · subst address
      rw [Discv5.Copy.RISCV64.patchRAM_at, Discv5.Copy.RISCV64.patchRAM_at]
    · have index := fun equal => eq (BitVec.eq_of_toNat_eq equal)
      rw [Discv5.Copy.RISCV64.patchRAM_outside _ _ _ _ index,
        Discv5.Copy.RISCV64.patchRAM_outside _ _ _ _ index]
      apply frame.2
      intro hit
      obtain ⟨a, write, physical⟩ := hit
      apply outside
      refine ⟨a, ?_, physical⟩
      unfold Writable at *
      rw [show outputSlot p (patchRAM s phys value) = outputSlot p s from
        congrArg (fun start => (⟨start, Discv5.SessionFind.slotSize⟩ : Region))
          (public_selection (patch_public entry peer value)).symm]
      exact write

theorem patch_readable {p : Placement} {s : Machine} {base phys : Address}
    (entry : Entry p s base) (peer : Peer p s base phys) (value : BitVec 8) (a : Address) :
    Readable p (patchRAM s phys value) a = Readable p s a := by
  have agrees := patch_public entry peer value
  have sameTable : tableLoan p (patchRAM s phys value) = tableLoan p s :=
    congrArg (fun base => (⟨base, Discv5.SessionFind.slotCount * Discv5.SessionFind.slotSize⟩ : Region))
      agrees.table.symm
  have sameOutput : outputSlot p (patchRAM s phys value) = outputSlot p s :=
    congrArg (fun base => (⟨base, Discv5.SessionFind.slotSize⟩ : Region)) (public_selection agrees).symm
  unfold Readable ImmutableData
  rw [sameTable, sameOutput]
  rfl

private theorem patch_writable {p : Placement} {s : Machine} {base phys : Address}
    (entry : Entry p s base) (peer : Peer p s base phys) (value : BitVec 8) (a : Address) :
    Writable p (patchRAM s phys value) a = Writable p s a := by
  unfold Writable outputSlot
  rw [← public_selection (patch_public entry peer value)]
  rfl

theorem patch_load_word {p : Placement} {initial s t : Machine} {base origin phys : Address}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (peer : Peer p initial base phys) (value : BitVec 8)
    (src dst : regidx) (imm : BitVec 12) (known : (rX_bits src).run s = .ok origin s)
    (span : SpanOf (Readable p initial) (origin + imm.signExtend 64) 8)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (written : (wX_bits dst (mappedBytes (view p s) (origin + imm.signExtend 64) 8)).run s = .ok () t) :
    (executeScalar (.LOAD (imm, src, dst, false, 8))).run (patchRAM s phys value) =
      .ok (.Retire_Success ()) (patchRAM t phys value) := by
  have protectedSpan : SpanOf (Readable p (patchRAM initial phys value)) (origin + imm.signExtend 64) 8 :=
    fun i hi => (patch_readable entry peer value _).symm ▸ span i hi
  apply load_word (patch_entry entry peer value) (frame.patch_peer entry peer value) src dst imm
    (patch_execution (commuting_read_x _) known _ _) protectedSpan aligned
  rw [patch_mapped_word value (fun i hi => peer.read _ (span i hi))]
  exact patch_execution (commuting_write_x _ _) written _ _

theorem patch_store_word {p : Placement} {initial s : Machine} {base origin phys word : Address}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (peer : Peer p initial base phys) (value : BitVec 8)
    (src dst : regidx) (imm : BitVec 12) (known : (rX_bits dst).run s = .ok origin s)
    (span : SpanOf (Writable p initial) (origin + imm.signExtend 64) 8)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (data : (rX_bits src).run s = .ok word s) :
    (executeScalar (.STORE (imm, src, dst, 8))).run (patchRAM s phys value) =
      .ok (.Retire_Success ()) (patchRAM (patchWord s (p.physical (origin + imm.signExtend 64)) word) phys value) := by
  let addr : Address := origin + imm.signExtend 64
  have patchedEntry := patch_entry entry peer value
  have protectedSpan : SpanOf (Writable p (patchRAM initial phys value)) addr 8 :=
    fun i hi => (patch_writable entry peer value _).symm ▸ span i hi
  have ram := patchedEntry.platform.writeWord _ (frame.patch_peer entry peer value).1 addr protectedSpan aligned
  have writes := store_word dst src imm ram aligned
    (patch_execution (commuting_read_x _) known _ _) rfl
    (patch_execution (commuting_read_x _) data _ _)
  rw [patch_word_commutes entry peer span aligned value] at writes
  exact writes

theorem patch_parent_retirement {p : Placement} {initial s updated : Machine}
    {base phys resumeAt : Address} {site : Site}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (peer : Peer p initial base phys) (value : BitVec 8)
    (member : site ∈ sites)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (effect : (executeScalar site.scalar).run
      (patchRAM (put s .nextPC (base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width)) phys value) =
        .ok (.Retire_Success ()) (patchRAM updated phys value))
    (nextPc : updated.regs.get? .nextPC = some resumeAt) :
    Replay base (link initial) (patchRAM s phys value) [observed s (base + BitVec.ofNat 64 site.offset) site]
      (patchRAM (put updated .PC resumeAt) phys value) :=
  retire_at (patch_entry entry peer value) (frame.patch_peer entry peer value) member pc effect nextPc

end Discv5.SessionPut.RISCV64
