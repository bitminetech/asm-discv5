import ImportedProofs.Secp256k1Sign.WhoJourneyScopeX86_64
import ImportedProofs.Secp256k1Sign.WhoFetchX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

open Crypto.HMACSHA256.X86_64 (savedBase)

def textByte (s : Cpu) (q : Address) :=
  ∃ n < extent, q = s.rip + BitVec.ofNat 64 n

structure Separate (s : Cpu) (i : Input) (q : Address) : Prop where
  save : 48 ≤ (q - savedBase s).toNat
  link : ∀ k < 8, q ≠ s.regs.rsp - 64 + BitVec.ofNat 64 k
  stack : ¬i.layout.stack.Contains q
  held : ¬OnWhoareyou.held i q
  action : ¬i.layout.actions.Contains q

structure TextLoans (W : Address → Prop) (l : LinkLayout) (s : Cpu) (i : Input) : Prop where
  targets : ∀ e, canonical (target l s.rip e) = true
  separate : ∀ q, W q → Separate s i q
  lookup : ∀ q, W q → ¬(RequestFind.X86_64.stack (toLookup l s)).Contains q

def Retains (W : Address → Prop) (s t : Cpu) :=
  ∀ q, W q → t.mem.read q = s.mem.read q

theorem Retains.refl (s : Cpu) : Retains W s s := fun _ _ => rfl

theorem Retains.via (h : Retains W s t) (e : u.mem = t.mem) : Retains W s u :=
  fun q hit => by rw [e]; exact h q hit

theorem Retains.next (h : Retains W s t)
    (e : ∀ q, W q → u.mem.read q = t.mem.read q) : Retains W s u :=
  fun q hit => (e q hit).trans (h q hit)


theorem Retains.push {back : Val} (h : Retains W s t) (o : TextLoans W l s i)
    (mem : u.mem = t.mem.writeSize .q (s.regs.rsp - 64) back) : Retains W s u := by
  apply h.next
  intro q hit
  rw [mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact (o.separate q hit).link

theorem Retains.installed {exec} (h : Retains (textByte s) s t) (start : Installed l exec s.rip s) :
    Installed l exec s.rip t := by
  refine ⟨start.fit,?_,start.executable⟩
  intro k hk
  have len : (bytes l).length = extent := by cases l <;> rfl
  exact (h _ ⟨k,by rw [len] at hk; exact hk,rfl⟩).trans (start.loaded k hk)

abbrev Visits := List (Block × Cpu)

def Loaded (W : Address → Prop) (s : Cpu) (visits : Visits) :=
  ∀ w ∈ visits, w.2.rip = s.rip + BitVec.ofNat 64 (offset w.1) ∧ Retains W s w.2

theorem Loaded.append {a b} (x : Loaded W s a) (y : Loaded W s b) : Loaded W s (a ++ b) := by
  intro w hit
  exact (List.mem_append.mp hit).elim (x w) (y w)

theorem Loaded.single {b : Block} (pc : t.rip = s.rip + BitVec.ofNat 64 (offset b))
    (same : Retains W s t) : Loaded W s [(b,t)] := by
  intro w hit
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨pc,same⟩

def callVisits (l : LinkLayout) (e : Edge) (t : Cpu) : Visits :=
  [(.args e,t),(.call e,execute (block l (.args e)) t)]

theorem enter_loaded {e : Edge} (pc : t.rip = s.rip + BitVec.ofNat 64 (offset (.args e)))
    (text : Retains W s t)
    (call : (execute (block l (.args e)) t).rip = s.rip + BitVec.ofNat 64 (site e))
    (keep : Retains W s (execute (block l (.args e)) t)) : Loaded W s (callVisits l e t) :=
  (Loaded.single pc text).append (Loaded.single (b := .call e) call keep)


theorem PlainArgs.loaded {e : Edge} (args : PlainArgs l e)
    (pc : t.rip = s.rip + BitVec.ofNat 64 (offset (.args e)))
    (top : t.regs.rsp = s.regs.rsp - 56) (live : t.ms = none)
    (o : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (callVisits l e t) ∧ Retains W s (invokeSite l e t) := by
  obtain ⟨ip,sp,mem,ok,_⟩ := args t _ live pc
  refine ⟨enter_loaded pc text ip (text.via mem),?_⟩
  apply text.push (back := s.rip + BitVec.ofNat 64 (site e + 5)) o
  unfold invokeSite
  have call : execute (block l (.call e)) (execute (block l (.args e)) t) =
      enter l e s.rip (execute (block l (.args e)) t) := call_effect l e _ _ ok ip (o.targets e)
  rw [call,enter]
  have stack : t.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [show t.regs.get .rsp = _ from top,BitVec.sub_sub]
    rfl
  dsimp only
  rw [mem,sp,stack]

end Discv5.OnWhoareyou.X86_64
