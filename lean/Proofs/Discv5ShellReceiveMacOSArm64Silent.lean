import Proofs.Discv5ShellReceiveMacOSArm64Stage
import Proofs.Discv5ShellReceiveMacOSArm64AccessCut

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

theorem Stage.segment (h : Segment c.base c.stop s tr t) (current : LoadedAt c s l)
    (finish : LoadedAt c t l) (area : LoadArea watch c)
    (data : ∀ a, (Binding.LoaderByte (c.base-Linked.base) c.sp a ∨ watch a) → ∀ o ∈ tr,
      (∀ p n, o.read = some (p,n) → Apart a p n) ∧
      (∀ p n, o.write = some (p,n) → Apart a p n)) :
    Stage watch c s t l l tr.length [] := by
  refine ⟨rfl,finish,tr,[],Nat.le_refl _,.block (h.block.changes ?_) ?_⟩
  · intro w hw o ho
    obtain ⟨i,pos⟩ := h.fetch_sites o ho
    have support := current.support w hw
    exact ⟨by rw [pos];exact area.code _ support i,data _ (.inl support) o ho⟩
  intro o ho a ha
  obtain ⟨i,pos⟩ := h.fetch_sites o ho
  exact ⟨by rw [pos];exact area.guardCode _ ha i,data _ (.inr ha) o ho⟩

def Silent (xs : List Observation) := ∀ o ∈ xs, o.read = none ∧ o.write = none

theorem Stage.silent (h : Segment c.base c.stop s tr t) (current : LoadedAt c s l)
    (area : LoadArea watch c) (mem : t.mem = s.mem) (len : tr.length = n) (quiet : Silent tr) :
    Stage watch c s t l l n [] := by
  rw [← len]
  apply Stage.segment h current (current.same mem) area
  intro a _ o ho
  obtain ⟨rd,wr⟩ := quiet o ho
  simp [rd,wr]

theorem disable_silent (h : Active c s) (pc : s.pc = sitePC c.base 41)
    (run : Segment c.base c.stop s tr t) (len : tr.length = 2) : Silent tr := by
  obtain ⟨tail,rfl,count,back⟩ := run.uncons ⟨41,by decide⟩ pc h.loans.idle.image
    (ins := .moveWide .W32 .MOVZ .x0 0 0) (by decide +kernel) (n := 1) len
  obtain ⟨last,rfl,zero,_⟩ := back.uncons ⟨42,by decide⟩ (by
    change s.pc + 4#64 = sitePC c.base 42
    rw [pc]; simp [sitePC,BitVec.add_assoc]) h.loans.idle.image
    (ins := .addSubImm .W64 .ADD .x1 .sp 224 false) (by decide +kernel) (n := 0) count
  rw [List.eq_nil_of_length_eq_zero zero]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
