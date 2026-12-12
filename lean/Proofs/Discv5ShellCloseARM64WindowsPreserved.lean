import Proofs.Discv5ShellCloseARM64WindowsSelect
import Proofs.Discv5ShellCloseARM64WindowsCall
import Proofs.Discv5ShellNowARM64SystemEpilogue

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (saved popPair popFinal)
open Discv5.Bucket.ARM64 (saveOrder)

set_option maxRecDepth 7500
set_option maxHeartbeats 2800000

abbrev retained (r : BitVec 5) : Prop := 18 ≤ r.toNat ∧ r.toNat < 29 ∧ (r.toNat < 19 ∨ 24 < r.toNat)

structure Preserved (s u : State) : Prop where
  regs : ∀ r, retained r → u.regs.read r = s.regs.read r
  vectors : ∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat < 16 →
    (u.vregs.read r).truncate 64 = (s.vregs.read r).truncate 64
  thread : u.tpidrEl0 = s.tpidrEl0
  symbols : u.symtab = s.symtab

private theorem regOther (u : State) (w r : BitVec 5) (v : Address) (other : r ≠ w) :
    (u.writeReg64 (.gpr w) v).regs.read r = u.regs.read r := by
  by_cases ignored : (w == 31#5) = true
  · simp only [State.writeReg64, ignored, if_true]
  · simp only [State.writeReg64, ignored, Bool.false_eq_true, if_false, RegFile.read, RegFile.write, other]

theorem Preserved.setPC {s u : State} (p : Preserved s u) (pc : Address) :
    Preserved s (u.setPC pc) := ⟨p.regs, p.vectors, p.thread, p.symbols⟩

theorem Preserved.advance {s u : State} (p : Preserved s u) :
    Preserved s u.advancePC := p.setPC _

theorem Preserved.flags {s u : State} (p : Preserved s u) (value : PState) :
    Preserved s (u.setPState value) := ⟨p.regs, p.vectors, p.thread, p.symbols⟩

theorem Preserved.mem {s u : State} (p : Preserved s u) (value : Memory) :
    Preserved s (u.setMem value) := ⟨p.regs, p.vectors, p.thread, p.symbols⟩

theorem Preserved.write {s u : State} (p : Preserved s u) {r : BitVec 5} (volatile : ¬ retained r)
    (value : Address) : Preserved s (u.writeReg64 (.gpr r) value) := by
  have unobserved (k : BitVec 5) (keep : retained k) : k ≠ r := by
    intro eq
    exact volatile (eq ▸ keep)
  refine ⟨fun k keep => (regOther _ _ _ _ (unobserved k keep)).trans (p.regs k keep), ?_, ?_, ?_⟩
  · intro k low high
    have unchanged : (u.writeReg64 (.gpr r) value).vregs = u.vregs := by
      unfold State.writeReg64
      split <;> rfl
    rw [unchanged]
    exact p.vectors k low high
  · have unchanged : (u.writeReg64 (.gpr r) value).tpidrEl0 = u.tpidrEl0 := by
      unfold State.writeReg64
      split <;> rfl
    exact unchanged.trans p.thread
  · have unchanged : (u.writeReg64 (.gpr r) value).symtab = u.symtab := by
      unfold State.writeReg64
      split <;> rfl
    exact unchanged.trans p.symbols

theorem Preserved.fresh (s : State) : Preserved s (saved s 4) := by
  have sp : Preserved s (((s.setMem (saved s 4).mem).writeReg64 .sp (saveBase s))) :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  exact ((sp.write (r := 29) (by decide) _).setPC _)

theorem Preserved.lifeSelection (s : State) (life : Discv5.ShellClose.Windows.Lifecycle) :
    Preserved s (lifeSelected s life) := by
  have contextKeep : Preserved s (held s) :=
    (((Preserved.fresh s).write (r := 19) (by decide) _).setPC _)
  have loaded : Preserved s (lifeLoaded s life) :=
    ((contextKeep.write (r := 9) (by decide) _).setPC _)
  exact (((loaded.flags _).setPC _).setPC _)

theorem Preserved.handleSelection (s : State) (c : Discv5.ShellClose.Windows.Context) :
    Preserved s (handleSelected s c) := by
  have loaded : Preserved s (handleLoaded s c) :=
    ((((Preserved.lifeSelection s c.life).write (r := 0) (by decide) _).setPC _))
  exact (((loaded.flags _).setPC _).setPC _)

private theorem fullLow (upper : BitVec 64) (x : BitVec 128) :
    (upper ++ x.truncate 64).truncate 64 = x.truncate 64 := by
  exact BitVec.setWidth_append_eq_right

theorem Preserved.native {s u : State} (p : Preserved s u) (base : Address)
    (name : NativeImport) (targets : ImportTargets) (replies : Replies) :
    Preserved s (afterCall base name targets replies u) := by
  let v := callTarget base name (name.target targets) (atThunk base name u)
  have thunk : Preserved s v := by
    have linked : Preserved s (atThunk base name u) := by
      exact ((p.write (r := 30) (by decide) _).setPC _)
    exact (((((linked.write (r := 16) (by decide) _).advance).write (r := 16) (by decide) _).advance).setPC _)
  let reply := replyFor replies name
  change Preserved s (reply.finish v)
  refine ⟨?_, ?_, thunk.thread, thunk.symbols⟩
  · intro r h
    have nonzero : r ≠ 0#5 := by
      intro e
      subst r
      have low := h.1
      contradiction
    have notVolatile : ¬(r.toNat < 18 ∨ r = 30#5) := by
      intro disj
      rcases disj with bad | bad
      · exact (Nat.not_lt_of_ge h.1) bad
      · subst r
        have hi := h.2.1
        contradiction
    change (if r = 0 then _ else if r.toNat < 18 ∨ r = 30 then _ else v.regs.read r) = _
    have zero : r ≠ 0 := nonzero
    have vol : ¬(r.toNat < 18 ∨ r = 30) := notVolatile
    rw [if_neg zero, if_neg vol]
    exact thunk.regs r h
  · intro r low upper
    change (if 8 ≤ r.toNat ∧ r.toNat < 16 then
      (reply.vectors r).extractLsb' 64 64 ++ (v.vregs.read r).truncate 64 else reply.vectors r).truncate 64 = _
    rw [if_pos ⟨low,upper⟩, fullLow]
    exact thunk.vectors r low upper

theorem Preserved.pop {s u : State} (p : Preserved s u) (k : Nat) (low : 0 < k) (high : k < 4) :
    Preserved s (popPair s u k) := by
  have casesK : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases casesK with rfl | rfl | rfl
  · exact (((p.write (r := 19) (by decide) _).write (r := 20) (by decide) _).advance)
  · exact (((p.write (r := 21) (by decide) _).write (r := 22) (by decide) _).advance)
  · exact (((p.write (r := 23) (by decide) _).write (r := 24) (by decide) _).advance)

theorem Preserved.finalPop {s u : State} (p : Preserved s u) :
    Preserved s (popFinal s u) := by
  have sp : Preserved s (u.writeReg64 .sp s.sp) := ⟨p.regs, p.vectors, p.thread, p.symbols⟩
  exact (((sp.write (r := 29) (by decide) _).write (r := 30) (by decide) _).advance)

end Discv5.ShellClose.ARM64.Windows
