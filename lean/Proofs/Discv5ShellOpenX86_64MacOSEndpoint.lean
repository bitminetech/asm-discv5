import Proofs.Discv5ShellOpenX86_64MacOSNameResult
import Proofs.Discv5ShellOpenX86_64MacOSEndpointOutput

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
open Discv5.ShellEndpoint (Sockaddr)
set_option maxRecDepth 5000

open Discv5.ShellEndpoint.X86_64 (fields familyTag)

omit host in
theorem nameStable (src : t.regs.rdi = localBase s) (stack : t.regs.rsp = localBase s) (link target : Val) :
    fields .macos (called t link target) = fields .macos t := by
  let child := called t link target
  have keep (i : Nat) (hi : i < 24) :
      child.mem.read (t.regs.rdi + BitVec.ofNat 64 i) = t.mem.read (t.regs.rdi + BitVec.ofNat 64 i) := by
    apply Discv5.Bucket.X86_64.writeN_outside
    intro l hl eq
    change l < 8 at hl
    change _ = t.regs.rsp - 8#64 + BitVec.ofNat 64 l at eq
    rw [src, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc] at eq
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at same
    change i % 2^64 = (18446744073709551608 + l % 2^64) % 2^64 at same
    omega
  have read (off : Nat) (sz : Size) (fit : off + sz.bytes ≤ 24) :
      child.mem.readSize sz (t.regs.rdi + BitVec.ofNat 64 off) =
        t.mem.readSize sz (t.regs.rdi + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (by omega)
  have fam : familyTag .macos child = familyTag .macos t := by
    have f : Discv5.ShellEndpoint.X86_64.family .macos child = Discv5.ShellEndpoint.X86_64.family .macos t := by
      exact read 1 .b (by decide)
    rw [familyTag, familyTag, f]
  change fields .macos child = _
  unfold fields
  rw [fam, show Discv5.ShellEndpoint.X86_64.input child = t.regs.rdi from rfl]
  rw [keep 2 (by decide), keep 3 (by decide), read 4 .d (by decide),
    read 8 .q (by decide), read 16 .q (by decide)]
  rfl

theorem runEndpoint (e : Entry g ep s) (p : Path ep s c flags t (initialized ep) 67 n log)
    (mem : NameMemory s t c) (src : t.regs.rdi = localBase s) (dst : t.regs.rsi = s.regs.rdx + 24)
    (bytes : NameBytes s c) {addr : Sockaddr} (valid : LocalAddress ep addr) (reply : c.replies.name = .ok addr) :
    ∃ u, Path ep s c flags u (withEndpoint ep (Discv5.ShellEndpoint.reference addr).2) 68 (n + 29) log ∧
      u.regs.r13 = t.regs.r13 := by
  have code : Code s (endpointBase s.rip) := by
    refine .inr (.inr (.inl ?_))
    simpa only [BitVec.add_zero] using offset_in e.endpointCodeValid
      (show 0 < (endpointText s.rip).size from by change 0 < (Discv5.ShellEndpoint.X86_64.image .macos).length; decide +kernel)
  let child := called t (s.rip + 285) (endpointBase s.rip)
  have call := p.call e (s.rip + 285) (endpointBase s.rip) (-525) rfl
    (by change s.rip + 280#64 + 5#64 = _; rw [BitVec.add_assoc]; rfl)
    (by rw [BitVec.add_assoc, endpointBase, BitVec.sub_eq_add_neg]; rfl) code
  have pc : child.rip = endpointBase s.rip := rfl
  have frame : Frame s child := LocalFrame.weak p.work.frame call.confined.localFrame
  have checked := endpoint_entry (child := child) e frame p.work.live pc call.stack src dst call.stored
  have setup : Working s (child.setReg .q .rsp (localBase s)) (initialized ep) :=
    p.work.confined e p.work.live p.work.stack.symm rfl rfl rfl call.confined
  obtain ⟨tag, six, payload⟩ := nameFields e mem bytes valid reply src
  have same : fields .macos child = fields .macos t := nameStable src p.work.stack _ _
  have familyEq : familyTag .macos child = addr.family :=
    (congrArg Sockaddr.family same).trans tag
  obtain ⟨u, events, done, size, _⟩ := X86_64.MacOS.discv5_shell_endpoint.equal.termination _ _ checked
  obtain ⟨live, link, sp, regs⟩ := X86_64.MacOS.discv5_shell_endpoint.equal.abi _ _ _ _ checked done
  have result := X86_64.MacOS.discv5_shell_endpoint.equal.reference _ _ _ _ checked done
  have memory := (X86_64.MacOS.discv5_shell_endpoint.equal.memorySafety _ _ _ _ checked done).2
  have limited : ∀ a, ¬(endpointRegion s).Contains a → u.mem.read a = child.mem.read a := by
    intro a away
    apply memory a
    change ¬(⟨child.regs.rsi, 32⟩ : Region).Contains a
    rw [show child.regs.rsi = s.regs.rdx + 24 from dst]; exact away
  have stack : u.regs.rsp = localBase s := by
    rw [sp, call.stack, localBase]
    change s.regs.rsp - 208#64 + 8#64 = s.regs.rsp - 200#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  have work : Working s u (withEndpoint ep (Discv5.ShellEndpoint.reference addr).2) := by
    refine endpointWork e setup live stack (regs .rbx (by simp)) (regs .rbp (by simp)) (regs .r12 (by simp))
      limited ?_
    rw [← payload, ← same, ← dst]
    exact result.2
  have safe := checked_endpoint_trace e checked pc call.stack src dst done
  have shape : NameShape (layout ep s) c.replies child :=
    ⟨pc, src, dst, call.stack, call.stored, addr, reply, familyEq, fun h =>
      addressTests child addr (by rw [same]; exact (six h).1) (by rw [same]; exact (six h).2)⟩
  have active : child.rip ≠ continuation s := fun eq => e.returnOutside ((pc.symm.trans eq) ▸ code)
  have actual : Discv5.ShellEndpoint.X86_64.Completed .macos (endpointBase s.rip) (s.rip + 285) child events u := by
    rw [← pc, ← call.stored]
    exact done
  have run := Replay.endpoint (c := c) (flags := flags) pc active call.stored call.stack actual (.done _)
  obtain ⟨trace, before, bound, within, guide⟩ := p.body
  refine ⟨u, ⟨work, link.trans call.stored,
    p.pending.local e (call.confined.localFrame.trans (fun a away => limited a
      (fun hit => away (.inr (.inr (endpointInside e hit)))))),
    trace ++ (.user (projected (layout ep s) 67) :: events.map .endpoint), ?_, ?_, ?_, ?_⟩,
    regs .r13 (by simp)⟩
  · simpa only [List.append_nil, List.cons_append, List.nil_append] using before.append (call.run.append run)
  · simp only [List.length_append, List.length_cons, List.length_map]; omega
  · exact within.append ((TraceWithin.single call.safe).append safe)
  · simpa only [List.append_nil] using guide.append
      (.endpoint checked shape done (.done 68))

end Discv5.ShellOpen.X86_64.MacOS
