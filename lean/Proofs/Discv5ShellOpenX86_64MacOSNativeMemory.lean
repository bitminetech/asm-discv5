import Proofs.Discv5ShellOpenX86_64MacOSLoaderSafety
import Proofs.Discv5ShellOpenMacOS

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

def asked (s : Cpu) (ep : UDPEndpoint) (c : Exchange) (op : Operation) :=
  request (scratch s) ep (Discv5.ShellOpen.Linux.allocated c.replies) op

theorem request_inside (e : Entry g ep s) (c : Exchange) (op : Operation)
    {a : Address} {b : UInt8} (hit : (a,b) ∈ writes c (asked s ep c op)) :
    (workArea s).Contains a := by
  obtain ⟨fd,p,q,size,kind,inside⟩ := writesInside _ _ hit
  cases op <;> simp only [asked,request,Call.name.injEq] at kind <;> try contradiction
  rcases kind with ⟨_,rfl,rfl,_⟩
  rcases inside with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · simpa only [BitVec.add_zero,BitVec.ofNat_eq_ofNat] using
      workspace e (off := 0) (width := 128) (by decide) i.val i.isLt
  · exact workspace e (off := 128) (width := 4) (by decide) i.val i.isLt

omit host in
theorem edits_confined (m : Mem) (xs : List (Address × UInt8))
    (inside : ∀ a byte, (a, byte) ∈ xs → (workArea s).Contains a) :
    Confined s m (applyWrites m xs) := by
  induction xs generalizing m with
  | nil => exact fun _ _ => rfl
  | cons item tail ih =>
    have rest := ih (m.write item.1 item.2.toBitVec) (fun a b h => inside a b (List.mem_cons_of_mem _ h))
    refine Confined.trans ?_ rest
    intro a away
    have ne : a ≠ item.1 := fun same => away (same.symm ▸ inside item.1 item.2 List.mem_cons_self)
    simp [Mem.read, Mem.write, Ne.symm ne]

theorem Working.system (w : Working s t v) (e : Entry g ep s)
    (mem : SystemFrame s t.mem u.mem)
    (live : u.ms = none) (sp : u.regs.rsp = t.regs.rsp) (src : u.regs.rbx = t.regs.rbx)
    (ctx : u.regs.rbp = t.regs.rbp) (evt : u.regs.r12 = t.regs.r12) :
    Working s u v := by
  refine ⟨live, sp.trans w.stack, src.trans w.input, ctx.trans w.ctx, evt.trans w.event,
    mem.frame w.frame, ?_, ?_, ?_⟩
  · intro k hk
    rw [← w.saved k hk]
    apply read_word_unchanged
    intro j hj
    exact mem.caller e (by simp) (spill_span e (by omega) (by omega) hj)
  · intro j lo hi
    exact (mem.caller e (by simp) (offset_in (e.regionsValid (context s) (by simp)) hi)).trans
      (w.tail j lo hi)
  · rw [← w.output]
    funext i
    apply read_word_unchanged
    intro j hj
    apply mem.caller e _ (i.within e hj)
    unfold Cell.region
    split <;> simp

theorem stackLink (e : Entry g ep s) {j : Nat} (hj : j < 8) :
    (frame s.regs.rsp).Contains (s.regs.rsp - 208 + BitVec.ofNat 64 j) := by
  simpa only [BitVec.add_zero] using stack_span e (width := 208) (off := 0) (i := j)
    (by decide) (by omega)

theorem tlsStore (e : Entry g ep s) (m : Mem) (value : Val) :
    SystemFrame s m (m.writeSize .d host.tls value) :=
  sysStore m _ _ 4 _ (tlsMember s) (fun _ hi => systemInside e (tlsMember s) hi)

end Discv5.ShellOpen.X86_64.MacOS
