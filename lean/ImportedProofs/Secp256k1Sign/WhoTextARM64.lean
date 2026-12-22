import ImportedProofs.Secp256k1Sign.WhoJourneyScopeARM64
import ImportedProofs.Secp256k1Sign.WhoFetchARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

def textByte (s : State) (q : Address) :=
  ∃ n < extent, q = s.pc + BitVec.ofNat 64 n

structure Separate (s : State) (i : Input) (q : Address) : Prop where
  save : 96 ≤ (q - (s.sp - 96)).toNat
  stack : ¬i.layout.stack.Contains q
  held : ¬OnWhoareyou.held i q
  action : ¬i.layout.actions.Contains q

structure TextLoans (l : LinkLayout) (s : State) (i : Input) : Prop where
  separate : ∀ q, textByte s q → Separate s i q
  lookup : ∀ q, textByte s q → ¬(RequestFind.ARM64.stack (toLookup l s)).Contains q

def Retains (s t : State) :=
  ∀ q, textByte s q → t.mem.cells q = s.mem.cells q

theorem Retains.refl (s : State) : Retains s s := fun _ _ => rfl

theorem Retains.via (h : Retains s t) (e : u.mem = t.mem) : Retains s u :=
  fun q hit => by rw [e]; exact h q hit

theorem Retains.setPC {ip : Address} (h : Retains s t) (step : u = t.setPC ip) :
    Retains s u := by
  subst u
  exact h.via rfl

theorem Retains.next (h : Retains s t)
    (e : ∀ q, textByte s q → u.mem.cells q = t.mem.cells q) : Retains s u :=
  fun q hit => (e q hit).trans (h q hit)

theorem Retains.installed (h : Retains s t) (start : Installed l s.pc s) :
    Installed l s.pc t := by
  have keep (k : Nat) (hk : k < (bytes l).length) :=
    h _ ⟨k,by rw [show (bytes l).length = extent by cases l <;> rfl] at hk; exact hk,rfl⟩
  refine ⟨start.fit,start.aligned,fun k hk => (read8_of_cell _ (keep k hk)).trans (start.loaded k hk),?_⟩
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro k hk
  unfold Memory.perm
  rw [keep k hk]
  exact (allPerm_true_iff _ (·.x) _ _).mp start.executable _ hk

abbrev Visits := List (Block × State)

def Loaded (s : State) (visits : Visits) :=
  ∀ w ∈ visits, w.2.pc = s.pc + BitVec.ofNat 64 (offset w.1) ∧ Retains s w.2

theorem Loaded.append {a b} (x : Loaded s a) (y : Loaded s b) : Loaded s (a ++ b) := by
  intro w hit
  exact (List.mem_append.mp hit).elim (x w) (y w)

theorem Loaded.single {b : Block} (pc : t.pc = s.pc + BitVec.ofNat 64 (offset b))
    (same : Retains s t) : Loaded s [(b,t)] := by
  intro w hit
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨pc,same⟩

def enter (l : LinkLayout) (e : Edge) (t : State) : Visits :=
  [(.args e,t),(.call e,runDecoded (block l (.args e)) t)]

theorem enter_loaded {e : Edge} (pc : t.pc = s.pc + BitVec.ofNat 64 (offset (.args e)))
    (text : Retains s t)
    (call : (runDecoded (block l (.args e)) t).pc = s.pc + BitVec.ofNat 64 (site e))
    (keep : Retains s (runDecoded (block l (.args e)) t)) : Loaded s (enter l e t) :=
  (Loaded.single pc text).append (Loaded.single (b := .call e) call keep)

theorem PlainArgs.loaded {e : Edge} (args : PlainArgs l e)
    (pc : t.pc = s.pc + BitVec.ofNat 64 (offset (.args e))) (text : Retains s t) :
    Loaded s (enter l e t) ∧ Retains s (invokeSite l e t) := by
  obtain ⟨pos,_,mem,_⟩ := args t _ pc
  refine ⟨enter_loaded pc text pos (text.via mem),text.via ?_⟩
  rw [invokeSite,show block l (.call e) = [branch l e] from rfl,call_effect _ _ _ _ pos]
  exact mem

end Discv5.OnWhoareyou.ARM64
