import Proofs.Discv5ShellReceiveMacOSX86ReceivePost

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


theorem receive_sign_stage (h : At s exports u 788) (b : ReceiveSpace s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    let pos := if u.regs.rax.msb then 866 else 793
    let v := (testRet u .q .rax 3).setRip (s.rip + BitVec.ofNat 64 pos)
    At s exports v pos ∧ Stage watch s exports u v l l 2 [] := by
  have landing : canonical (u.rip + 3 + 2 + 73) = true := by
    rw [h.site,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc];exact b.landing
  obtain ⟨xs,n,run⟩ := sign_dispatch (s := u) h.live h.stable.image h.site
    (b.outside 154) (b.outside 155) landing
  have loc : (if u.regs.rax.msb then u.rip + 78 else u.rip + 5) =
      s.rip + BitVec.ofNat 64 (if u.regs.rax.msb then 866 else 793) := by
    rw [h.site];split <;> rw [BitVec.add_assoc] <;> rfl
  rw [loc] at run
  refine ⟨⟨⟨h.live,h.forward,h.stable,h.stack,h.socket,h.event,h.descriptor⟩,rfl⟩,
    Stage.silent run current area rfl n ?_⟩
  have test : instruction 154 = ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ := by decide +kernel
  have jump : instruction 155 = ⟨.jcc .s 73,2⟩ := by decide +kernel
  have next : (step (instruction 154) u).rip = pcAt s.rip 155 := by
    rw [test,test_retired _ _ _ _ h.live]
    change u.rip + 3 = s.rip + 791
    rw [h.site,BitVec.add_assoc];rfl
  rw [run.two 154 155 h.site next n,test,jump]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
