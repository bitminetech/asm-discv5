import Proofs.Discv5SessionPutRISCV64Copy

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

structure WriteContext (p : Placement) (s : Machine) (base : Address) (u : Machine) : Prop where
  stack : u.regs.get? .x2 = some (localStack s).base
  row : u.regs.get? .x21 = some (SelectedAddress p s)
  scratch : u.regs.get? .x26 = some (RISCV64.scratch s)
  needle : u.regs.get? .x9 = some (RISCV64.needle s)
  endpoint : u.regs.get? .x18 = some (RISCV64.endpoint s)
  writeKey : u.regs.get? .x19 = some (RISCV64.writeKey s)
  readKey : u.regs.get? .x20 = some (RISCV64.readKey s)
  savedPair : ∀ r, r = .x24 ∨ r = .x25 → u.regs.get? r = s.regs.get? r
  localMemory : ∀ a, (localStack s).Contains a →
    u.mem[(p.physical a).toNat]? = (spillState p s base 11).mem[(p.physical a).toNat]?

def protected_reg (r : Register) : Bool :=
  match r with
  | .x2 | .x21 | .x26 | .x9 | .x18 | .x19 | .x20 | .x24 | .x25 => true
  | _ => false

theorem WriteContext.keep {p : Placement} {s u v : Machine} {base : Address}
    (ctx : WriteContext p s base u) (regs : ∀ r, protected_reg r = true → v.regs.get? r = u.regs.get? r)
    (mem : ∀ a, (localStack s).Contains a → v.mem[(p.physical a).toNat]? = u.mem[(p.physical a).toNat]?) :
    WriteContext p s base v :=
  ⟨(regs .x2 rfl).trans ctx.stack, (regs .x21 rfl).trans ctx.row, (regs .x26 rfl).trans ctx.scratch,
    (regs .x9 rfl).trans ctx.needle, (regs .x18 rfl).trans ctx.endpoint, (regs .x19 rfl).trans ctx.writeKey,
    (regs .x20 rfl).trans ctx.readKey,
    fun r h => (regs r (by rcases h with rfl | rfl <;> rfl)).trans (ctx.savedPair r h), fun a localAddr => (mem a localAddr).trans (ctx.localMemory a localAddr)⟩

theorem WriteContext.put {p : Placement} {s u : Machine} {base : Address}
    (ctx : WriteContext p s base u) (r : Register) (v : RegisterType r) (volatile : protected_reg r = false) :
    WriteContext p s base (put u r v) := by
  refine ctx.keep ?_ (fun _ _ => rfl)
  intro other held
  apply read_put_other
  intro equal
  subst other
  rw [held] at volatile
  contradiction

theorem WriteContext.advance {p : Placement} {s u : Machine} {base : Address} {i j : Index}
    (ctx : WriteContext p s base u) (r : Register) (v : RegisterType r) (volatile : protected_reg r = false) :
    WriteContext p s base (writeAdvance base i j u r v) :=
  ((ctx.put .nextPC _ rfl).put r v volatile).put .PC _ rfl

theorem context_from_selection {p : Placement} {s t u : Machine} {base : Address}
    (found : Found p s base t)
    (chosen : Selected p s t base u (selected (Discv5.SessionFind.RISCV64.slotData p s)
      (Discv5.SessionFind.RISCV64.request p s) (Discv5.SessionFind.RISCV64.endpointBytes p s))) :
    WriteContext p s base u := by
  have fixed (r : Register) (held : protected_reg r = true) (row : r ≠ .x21) : u.regs.get? r = t.regs.get? r := by
    cases r <;> simp only [protected_reg, Bool.false_eq_true] at held
    all_goals
      first
      | contradiction
      | exact chosen.state.quiet.kept _ (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨(fixed .x2 rfl (by decide)).trans found.stack, chosen.location,
    (fixed .x26 rfl (by decide)).trans found.scratch, (fixed .x9 rfl (by decide)).trans found.needle,
    (fixed .x18 rfl (by decide)).trans found.endpoint, (fixed .x19 rfl (by decide)).trans found.writeKey,
    (fixed .x20 rfl (by decide)).trans found.readKey, ?_, ?_⟩
  · intro r h
    exact (fixed r (by rcases h with rfl | rfl <;> rfl) (by rcases h with rfl | rfl <;> decide)).trans
      (found.savedPair r h)
  · intro a inside
    rw [chosen.state.quiet.mem]
    exact found.localMemory a inside

theorem not_copy_physical {p : Placement} {s : Machine} {base a : Address}
    (entry : Entry p s base) (ep : Bool) (inside : (localStack s).Contains a) :
    ¬CopyPhysical p s ep (p.physical a) := by
  intro h
  obtain ⟨i, hi, alias⟩ := h
  have chosen := output_field entry (offset := copyOffset ep) (width := 32) (by cases ep <;> decide) i hi
  have stack := localStack_inside entry inside
  have same := entry.platform.distinct _ _ (.inl chosen) (.inr stack) alias
  have tab := output_inside entry chosen
  exact (entry.stackApart a stack).2.1 (.inr (.inl (same ▸ tab)))

theorem WriteContext.afterCopy {p : Placement} {s u t : Machine} {base : Address} {ep : Bool}
    (entry : Entry p s base) (ctx : WriteContext p s base u) (copy : CopyDone p s u base ep t) :
    WriteContext p s base t := by
  refine ctx.keep ?_ (fun a inside => copy.outside _ (not_copy_physical entry ep inside))
  intro r h
  cases r <;> simp only [protected_reg, Bool.false_eq_true] at h
  all_goals first | contradiction | exact copy.kept _ rfl (by decide)

def firstCopyStart : Index := 35
def secondCopyStart : Index := 39

def setupCopyTrace (base : Address) (ep : Bool) : List Access :=
  if ep then [event base 39, event base 40, event base 41] else [event base 35, event base 36, event base 37]

theorem setup_copy {p : Placement} {s u : Machine} {base : Address} (entry : Entry p s base) (ep : Bool)
    (cursor : Cursor p s base (if ep then secondCopyStart else firstCopyStart) u)
    (ctx : WriteContext p s base u) :
    ∃ v trace, PatchSegment p s base u trace v ∧ trace.length = 3 ∧ GrantedTrace p s base trace ∧ trace = setupCopyTrace base ep ∧
      CopyReady p s base ep v ∧
      WriteContext p s base v ∧ v.mem = u.mem := by
  cases ep
  · let a := prepared base 35 u
    have atRow : a.regs.get? .x21 = some (SelectedAddress p s) :=
      (read_put_other _ _ _ _ (by decide)).trans ctx.row
    have rowRead : (rX_bits (.Regidx 21)).run a = .ok (SelectedAddress p s) a := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read a .x21 _ atRow]
    obtain ⟨first, next⟩ := cursor.moveAt (j := 36) entry .x10 (SelectedAddress p s) rfl (by decide)
      (.Regidx 21) (.Regidx 10) (SelectedAddress p s) rowRead rfl rfl rfl
    let followed := writeAdvance base 35 36 u .x10 (SelectedAddress p s)
    let b := prepared base 36 followed
    have ctx1 := ctx.advance (i := 35) (j := 36) .x10 (SelectedAddress p s) rfl
    have atNeedle : b.regs.get? .x9 = some (needle s) :=
      (read_put_other _ _ _ _ (by decide)).trans ctx1.needle
    have needleRead : (rX_bits (.Regidx 9)).run b = .ok (needle s) b := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read b .x9 _ atNeedle]
    obtain ⟨second, again⟩ := next.moveAt (j := 37) entry .x11 (needle s) rfl (by decide)
      (.Regidx 9) (.Regidx 11) (needle s) needleRead rfl rfl rfl
    obtain ⟨third, done⟩ := again.addAt (j := 38) entry .x12 32#64 rfl (by decide)
      (.Regidx 0) (.Regidx 12) 0 32 rfl rfl rfl rfl
    have ctx3 := ((ctx1.advance (i := 36) (j := 37) .x11 (needle s) rfl).advance
      (i := 37) (j := 38) .x12 32#64 rfl)
    refine ⟨_, _, first.append (second.append third), rfl,
      (grant_pure entry 35 rfl rfl).append ((grant_pure entry 36 rfl rfl).append (grant_pure entry 37 rfl rfl)), rfl, ⟨done, ?_, ?_, ?_, ctx3.stack⟩, ctx3, rfl⟩
    · simp (config := {decide := true}) only [writeAdvance, prepared, read_put_other, read_put]
      change some (SelectedAddress p s) = some (SelectedAddress p s + 0#64)
      rw [BitVec.add_zero]
    · simp (config := {decide := true}) only [writeAdvance, prepared, read_put_other, read_put]
      rfl
    · simp (config := {decide := true}) only [writeAdvance, prepared, read_put_other, read_put]
  · let a := prepared base 39 u
    have atRow : a.regs.get? .x21 = some (SelectedAddress p s) :=
      (read_put_other _ _ _ _ (by decide)).trans ctx.row
    have rowRead : (rX_bits (.Regidx 21)).run a = .ok (SelectedAddress p s) a := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read a .x21 _ atRow]
    obtain ⟨first, next⟩ := cursor.addAt (j := 40) entry .x10 (copyOutput p s true) rfl (by decide)
      (.Regidx 21) (.Regidx 10) (SelectedAddress p s) 32 rowRead rfl rfl rfl
    let followed := writeAdvance base 39 40 u .x10 (copyOutput p s true)
    let b := prepared base 40 followed
    have ctx1 := ctx.advance (i := 39) (j := 40) .x10 (copyOutput p s true) rfl
    have atEndpoint : b.regs.get? .x18 = some (endpoint s) :=
      (read_put_other _ _ _ _ (by decide)).trans ctx1.endpoint
    have endpointRead : (rX_bits (.Regidx 18)).run b = .ok (endpoint s) b := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read b .x18 _ atEndpoint]
    obtain ⟨second, again⟩ := next.moveAt (j := 41) entry .x11 (endpoint s) rfl (by decide)
      (.Regidx 18) (.Regidx 11) (endpoint s) endpointRead rfl rfl rfl
    obtain ⟨third, done⟩ := again.addAt (j := 42) entry .x12 32#64 rfl (by decide)
      (.Regidx 0) (.Regidx 12) 0 32 rfl rfl rfl rfl
    have ctx3 := ((ctx1.advance (i := 40) (j := 41) .x11 (endpoint s) rfl).advance
      (i := 41) (j := 42) .x12 32#64 rfl)
    refine ⟨_, _, first.append (second.append third), rfl,
      (grant_pure entry 39 rfl rfl).append ((grant_pure entry 40 rfl rfl).append (grant_pure entry 41 rfl rfl)), rfl, ⟨done, ?_, ?_, ?_, ctx3.stack⟩, ctx3, rfl⟩
    all_goals simp (config := {decide := true}) only [writeAdvance, prepared, read_put_other, read_put]
    rfl

end Discv5.SessionPut.RISCV64
