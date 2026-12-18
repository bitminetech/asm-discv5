import Proofs.Discv5ShellOpenX86_64MacOSSockaddrBoundary
import Proofs.Discv5ShellOpenX86_64MacOSSockaddrArgs

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 5000

theorem runSockaddr (e : Entry g ep s) (p : Path ep s c flags t (initialized ep) 51 n log)
    (src : t.regs.rdi = s.regs.rdi) (tag : t.regs.rsi = (family ep).toBitVec)
    (dst : t.regs.rdx = localBase s) :
    ∃ u, Path ep s c flags u (initialized ep) 52 (n + 27) log ∧
      Destination s u ep ∧ u.regs.r13 = t.regs.r13 ∧ u.regs.r15 = t.regs.r15 := by
  have code : Code s (sockaddrBase s.rip) := by
    refine .inr (.inl ?_)
    simpa only [BitVec.add_zero] using offset_in e.sockaddrCodeValid
      (show 0 < (sockaddrText s.rip).size from by change 0 < Discv5.ShellSockaddr.X86_64.Profile.macos.image.length; decide +kernel)
  let child := called t (s.rip + 221) (sockaddrBase s.rip)
  have call := p.call e (s.rip + 221) (sockaddrBase s.rip) (-605) rfl
    (by change s.rip + 216#64 + 5#64 = _; rw [BitVec.add_assoc]; rfl)
    (by rw [BitVec.add_assoc, sockaddrBase, BitVec.sub_eq_add_neg]; rfl) code
  have pc : child.rip = sockaddrBase s.rip := rfl
  have frame : Frame s child := LocalFrame.weak p.work.frame call.confined.localFrame
  have checked := sockaddrEntry (child := child) e frame p.work.live pc call.stack src dst call.stored
  have encoded := childEncoded e frame src
  obtain ⟨u, events, done, size, _⟩ := X86_64.MacOS.discv5_shell_sockaddr.equal.termination _ _ checked
  obtain ⟨live, link, sp, regs⟩ := X86_64.MacOS.discv5_shell_sockaddr.equal.abi _ _ _ _ checked done
  have result := X86_64.MacOS.discv5_shell_sockaddr.equal.reference _ _ _ _ _ checked encoded done
  have memory := (X86_64.MacOS.discv5_shell_sockaddr.equal.memorySafety _ _ _ _ checked done).2
  have confined : Confined s t.mem u.mem := call.confined.trans (by
    intro a away
    exact memory a (fun inside => away ((childOutput e (child := child) dst).2 _ inside)))
  have stack : u.regs.rsp = t.regs.rsp := by
    rw [sp, call.stack, p.work.stack, localBase]
    change s.regs.rsp - 208#64 + 8#64 = s.regs.rsp - 200#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have work : Working s u (initialized ep) :=
    p.work.confined e live stack (regs .rbx (by simp)) (regs .rbp (by simp))
      (regs .r12 (by simp)) confined
  have safe := sockaddrTrace e checked pc call.stack src dst done
  have shape : SocketShape (layout ep s) child := by
    refine ⟨pc, src, dst, tag, ?_, call.stack, call.stored⟩
    cases ep <;> exact encoded.2.1
  have active : child.rip ≠ continuation s := fun eq => e.returnOutside ((pc.symm.trans eq) ▸ code)
  have actual : Discv5.ShellSockaddr.X86_64.Completed .macos (sockaddrBase s.rip) (s.rip + 221) child events u := by
    rw [← pc, ← call.stored]
    exact done
  have run := Replay.sockaddr (c := c) (flags := flags) pc active call.stored call.stack actual (.done _)
  obtain ⟨trace, before, bound, within, guide⟩ := p.body
  refine ⟨u, ⟨work, link.trans call.stored, p.pending.local e confined.localFrame,
    trace ++ (.user (projected (layout ep s) 51) :: events.map .sockaddr), ?_, ?_, ?_, ?_⟩,
    destinationBytes (child := child) dst tag result, regs .r13 (by simp), regs .r15 (by simp)⟩
  · simpa only [List.append_nil, List.cons_append, List.nil_append] using before.append (call.run.append run)
  · simp only [List.length_append, List.length_cons, List.length_map]; omega
  · exact within.append ((TraceWithin.single call.safe).append safe)
  · simpa only [List.append_nil] using guide.append
      (.sockaddr checked shape done (.done 52))

end Discv5.ShellOpen.X86_64.MacOS
