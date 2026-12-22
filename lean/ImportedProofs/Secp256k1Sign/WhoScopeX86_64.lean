import ImportedProofs.Secp256k1Sign.WhoJourneyRouteX86_64
import ImportedProofs.Secp256k1Sign.InitScopeX86_64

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

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

def matchAddress (i : Input) := request i ((find i).getD 0)

structure FrameRights (scope : BorrowScope) (s : Cpu) (i : Input) : Prop where
  text : covers scope.protected s.rip 608
  stack : covers scope.exclusive (s.regs.rsp - 56) 56
  pushed : covers scope.exclusive (s.regs.rsp - 56 - 8) 8
  link : covers scope.protected s.regs.rsp 8
  state : covers scope.exclusive i.layout.state 245392
  work : covers scope.exclusive i.layout.scratch.base 11080
  record : covers scope.exclusive (matchAddress i) 152
  session : covers scope.exclusive (chosenSlot i).base 112

def inRange (s : Cpu) (i : Input) (d : DataAccess) :=
  Covered (s.regs.rsp - 56) 56 d.address d.bytes ∨
  Covered (s.regs.rsp - 56 - 8) 8 d.address d.bytes ∨
  (d.write = false ∧ Covered s.regs.rsp 8 d.address d.bytes) ∨
  Covered i.layout.state 245392 d.address d.bytes ∨
  Covered i.layout.scratch.base 11080 d.address d.bytes ∨
  Covered (matchAddress i) 152 d.address d.bytes ∨
  Covered (chosenSlot i).base 112 d.address d.bytes

def contained (s : Cpu) (i : Input) (tr : List Event) :=
  ∀ e ∈ tr, Covered s.rip 608 e.1 e.2.1.len ∧ ∀ d ∈ e.2.2, inRange s i d

def bounded (s : Cpu) (i : Input) (tr : List (List Event)) :=
  ∀ block ∈ tr, contained s i block

theorem bounded_append {a b} :
    bounded s i (a ++ b) ↔ bounded s i a ∧ bounded s i b := by
  simp only [bounded,List.mem_append,or_imp,forall_and]

theorem FrameRights.byte {d : DataAccess} (h : FrameRights scope s i) (ok : inRange s i d)
    (k : Nat) (small : k < d.bytes) :
    scope.protected (d.address + BitVec.ofNat 64 k) ∧
    (d.write = true → scope.exclusive (d.address + BitVec.ofNat 64 k)) := by
  rcases ok with a | a | ⟨read,a⟩ | a | a | a | a
  all_goals obtain ⟨b,fit,eq⟩ := a.byte k small
  all_goals rw [eq]
  · exact ⟨.inr (h.stack b fit),fun _ => h.stack b fit⟩
  · exact ⟨.inr (h.pushed b fit),fun _ => h.pushed b fit⟩
  · exact ⟨h.link b fit,fun write => by simp [read] at write⟩
  · exact ⟨.inr (h.state b fit),fun _ => h.state b fit⟩
  · exact ⟨.inr (h.work b fit),fun _ => h.work b fit⟩
  · exact ⟨.inr (h.record b fit),fun _ => h.record b fit⟩
  · exact ⟨.inr (h.session b fit),fun _ => h.session b fit⟩

theorem FrameRights.protected {tr} (h : FrameRights scope s i) (ok : bounded s i tr) :
    Protected scope (tr.flatten.map reported) := by
  apply protect
  apply EventsSafe.allowed
  intro e hit
  obtain ⟨b,member,event⟩ := List.mem_flatten.mp hit
  obtain ⟨pc,data⟩ := ok b member e event
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨k,fit,rfl⟩ | ⟨d,mem,_,k,fit,rfl⟩)
    · obtain ⟨b,small,eq⟩ := pc.byte k fit
      exact eq.symm ▸ h.text b small
    · exact (h.byte (data d mem) k fit).1
  · rintro _ ⟨d,mem,write,k,fit,rfl⟩
    exact (h.byte (data d mem) k fit).2 write

theorem match_eq (h : find i = some j) : matchAddress i = request i j := by
  rw [matchAddress,h]
  rfl

theorem waiting_address (h : waiting i = some j) : matchAddress i = request i j :=
  match_eq (waiting_iff.mp h).1

end Discv5.OnWhoareyou.X86_64
