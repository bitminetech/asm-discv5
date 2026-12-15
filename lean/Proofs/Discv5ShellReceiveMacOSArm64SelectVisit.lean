import Proofs.Discv5ShellReceiveMacOSArm64SelectOverlay

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Zero.ARM64 (fill)
variable {p : Address} {x y : BitVec 32} {old : CancelState} {q : Queue}

variable {origin due : Nat} {result : SelectCompletion due origin}

def selectCheck (c : Context) (p : Address) (x y : BitVec 32) (abi : ABICompletion)
    (out : SelectOutput result) : Contract :=
  expects (.common .select) (waitSet p x y) c.sp (sitePC c.base 132) abi (fun dest reply =>
    SetImage dest.mem p x.toNat y.toNat ∧ SetSpace c dest.mem p x y ∧
    reply = waitReply c dest p x y result out)

theorem Invocation.select_stage {out : SelectOutput result}
    (call : Invocation c Service.selectWait s (waitSet p x y) abi (waitReply c s p x y result out) tr t)
    (h : Active c s) (data : SetImage s.mem p x.toNat y.toNat) (space : SetSpace c s.mem p x y)
    (current : LoadedAt c s l) (area : LoadArea watch c) (heap : BitmapArea watch c p x y) :
    Stage watch c s t l (l.advance c Service.selectWait.image) 12 [selectCheck c p x y abi out] := by
  apply Visit.stage (site := Service.selectWait)
  apply call.area_visit h current area heap.keep (select_delta ..)
  intro writes support dest eq
  rw [eq]
  refine ⟨data.edited heap support,space.keep (loader_changes support _),?_⟩
  unfold waitReply
  rw [eq]
  exact congrArg (ServiceReturn.mk out.value) (select_overlay s.mem area heap support result)

theorem select_arrival {u : State} (pre : AtSelect c u s p x y)
    (space : SetSpace c s.mem p x y) (current : LoadedAt c s l) (area : LoadArea watch c)
    (heap : BitmapArea watch c p x y) (abi : ABICompletion) :
    let writes := (l.advance c Service.selectWait.image).writes
    ∃ xs dest, xs.length ≤ 12 ∧ dest.pc = c.exports (NativeService.common .select).symbol ∧
      request (.common .select) dest = waitSet p x y ∧ SetImage dest.mem p x.toNat y.toNat ∧
      SetSpace c dest.mem p x y ∧ dest.mem = Binding.overlay writes s.mem ∧
      Binding.Run c.base c.stop l.binder c.exports (changeBytes l.writes s) xs
        (l.events c Service.selectWait.image) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ l.events c Service.selectWait.image, SafeBoundary watch c.base e) := by
  have start : Stage watch c s s l l 0 [] := ⟨rfl,current,[],[],by decide,.block (.done _) (by simp)⟩
  obtain ⟨xs,dest,n,pc,args,mem,run⟩ :=
    start.arrive area pre.live pre.site Service.selectWait pre.args abi
  have support := current.support_after Service.selectWait
  exact ⟨xs,dest,n,pc,args,by rw [mem];exact pre.image.edited heap support,
    by rw [mem];exact space.keep (loader_changes support _),mem,run⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
