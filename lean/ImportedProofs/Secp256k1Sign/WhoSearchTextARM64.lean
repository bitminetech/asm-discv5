import ImportedProofs.Secp256k1Sign.WhoTextARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)

def searchVisits (l : LinkLayout) (s : State) (i : Input) (t : State) : Visits :=
  enter l .findRequest s ++ [(.test .found,t)] ++
  if (find i).isSome then [(.test .pending,runDecoded (block l (.test .found)) t)] else []

theorem Arrived.loaded (a : Arrived l s i t xs) (o : Opening l s i) (h : TextLoans W l s i) :
    Loaded W s (searchVisits l s i t) ∧ Retains W s (dispatch l i t) := by
  have saved (q : Address) (hit : W q) :
      (frameMem s 96).cells q = s.mem.cells q :=
    writeWords_outside _ _ _ 12 _ (h.separate q hit).save
  have first : Loaded W s (enter l .findRequest s) := by
    have step := open_frame s o.start.save
    refine enter_loaded ?_ (.refl _) step.pc ?_
    · change s.pc = s.pc + 0#64
      rw [BitVec.add_zero]
    · rw [open_decoded]
      intro q hit
      rw [step.memory]
      exact saved q hit
  have lookup : Retains W s (toLookup l s) := by
    obtain ⟨_,_,_,_,_,_,mem,_⟩ := entry_shape l s o.start.save
    intro q hit
    rw [mem]
    exact saved q hit
  have found := lookup.next (u := t) (fun q hit => a.run.safe.2.1 q (h.lookup q hit))
  have pc : t.pc = s.pc + 40 := a.run.abi.1.trans a.run.loan.back
  refine ⟨?_,found.via a.check.mem⟩
  unfold searchVisits
  apply (first.append (Loaded.single (b := .test .found) pc found)).append
  cases f : find i with
  | none => simp [Loaded]
  | some k =>
    have ok : pointer i ≠ 0#64 := pointer_active f o.valid.state.1
    rw [a.run.test l s.pc,if_neg ok]
    exact Loaded.single (b := .test .pending) rfl (found.via rfl)

theorem Gate.loaded (l : LinkLayout) (g : Gate s i t) (wait : waiting i = some j)
    (text : Retains W s t) (read : t.mem.canRead (i.layout.scratch.base + 8) 8 = true) :
    Loaded W s (enter l .drawKey t) ∧ Retains W s (drawEntry l t) := by
  have step := g.draw wait read l
  rw [← g.work] at read
  have draw := draw_key t read
  have pc : t.pc = s.pc + 60 := by rw [g.pc,wait];rfl
  have pos : (runDecoded (drawArgs .key) t).pc = s.pc + 84 := by rw [draw.1,pc,BitVec.add_assoc];rfl
  exact ⟨enter_loaded pc text pos (text.via draw.2.2.1),text.via step.2⟩

end Discv5.OnWhoareyou.ARM64
