import ImportedProofs.Discv5NodesSend.ARM64Writer

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)

theorem Prepared.scalar {j : Site} {a : Id} {v : Word} {xs}
    (o : Start l i r code initial) (ready : Prepared l r code initial j a s)
    (args : ScalarArgs l a v s)
    (bound : a.length + (RLPUInt.reference v).length ≤ (response r).payload.length)
    (entry : RLPUInt.ARM64.Entry s)
    (run : RLPUInt.ARM64.Completed s t xs) :
    Writing l r code initial j (a ++ (RLPUInt.reference v)) t := by
  have abi := links.scalar.abi s t xs entry run
  have keep := abi.2.2.2
  obtain ⟨ptr,put⟩ := scalar_effect links.scalar args (slice o.space bound) entry run
  have frame := ready.frame.trans (put.frame o.space bound)
  have stored := put.stored o.space bound ready.stored
  refine ⟨abi.1.trans ready.back,abi.2.1.trans args.sp,(keep.registers 28 (by decide)).trans ready.work,
    (keep.registers 19 (by decide)).trans ready.lo,
    (keep.registers 20 (by decide)).trans ready.hi,
    (keep.registers 21 (by decide)).trans ready.total,
    (keep.registers 22 (by decide)).trans ready.size,?_,abi.2.2.1,ptr,frame,stored⟩
  refine Eq.trans ?_ ready.fixed
  have e := congrArg State.vregs keep.ambient
  have f := congrArg State.fpsr keep.ambient
  have g := congrArg State.tpidrEl0 keep.ambient
  exact Prod.ext e (Prod.ext f (Prod.ext g (keep.registers 18 (by decide))))

theorem Prepared.header {j : Site} {a : Id} {v : Word} {xs}
    (o : Start l i r code initial) (ready : Prepared l r code initial j a s)
    (args : HeaderArgs l a v s)
    (bound : a.length + (RLPHeader.reference v 192#64).length ≤ (response r).payload.length)
    (entry : RLPHeader.ARM64.Entry s)
    (run : RLPHeader.ARM64.Completed s t xs) :
    Writing l r code initial j (a ++ (RLPHeader.reference v 192#64)) t := by
  have abi := links.header.abi s t xs entry run
  have keep := abi.2.2.2
  obtain ⟨ptr,put⟩ := header_effect links.header args (slice o.space bound) entry run
  have frame := ready.frame.trans (put.frame o.space bound)
  have stored := put.stored o.space bound ready.stored
  refine ⟨abi.1.trans ready.back,abi.2.1.trans args.sp,(keep.registers 28 (by decide)).trans ready.work,
    (keep.registers 19 (by decide)).trans ready.lo,
    (keep.registers 20 (by decide)).trans ready.hi,
    (keep.registers 21 (by decide)).trans ready.total,
    (keep.registers 22 (by decide)).trans ready.size,?_,abi.2.2.1,ptr,frame,stored⟩
  refine Eq.trans ?_ ready.fixed
  have e := congrArg State.vregs keep.ambient
  have f := congrArg State.fpsr keep.ambient
  have g := congrArg State.tpidrEl0 keep.ambient
  exact Prod.ext e (Prod.ext f (Prod.ext g (keep.registers 18 (by decide))))

theorem Writing.scalar (o : Start l i r code initial) (w : Writing l r code initial 13 r.idBytes s)
    (m : ScalarMapping (scalarCall initial.pc s) code)
    (g0 : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true) :
    Replay initial.pc (continuation initial) s (scalarEvents initial.pc) (scalarCall initial.pc s) ∧
    Prepared l r code initial 15 r.idBytes (scalarCall initial.pc s) ∧
    ScalarArgs l r.idBytes r.total (scalarCall initial.pc s) ∧
    RLPUInt.ARM64.Entry (scalarCall initial.pc s) := by
  have path := scalar_call o.entry (w.cursor o g0)
  have arg : ScalarArgs l r.idBytes r.total (scalarCall initial.pc s) := by
    exact ⟨⟨o.arch,w.sp,w.live⟩,w.ptr,w.total⟩
  exact ⟨path,⟨rfl,w.work,w.lo,w.hi,w.total,w.size,w.fixed,w.frame,w.stored⟩,arg,
    scalar_entry o.space arg (slice o.space (space_total r)) m⟩

theorem Writing.header (o : Start l i r code initial) (w : Writing l r code initial 15 (mid r) s)
    (m : HeaderMapping (headerCall initial.pc s) code)
    (g0 : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true) :
    Replay initial.pc (continuation initial) s (headerEvents initial.pc) (headerCall initial.pc s) ∧
    Prepared l r code initial 18 (mid r) (headerCall initial.pc s) ∧
    HeaderArgs l (mid r) r.size (headerCall initial.pc s) ∧
    RLPHeader.ARM64.Entry (headerCall initial.pc s) := by
  have path := header_call o.entry (w.cursor o g0)
  have arg : HeaderArgs l (mid r) r.size (headerCall initial.pc s) := by
    exact ⟨⟨o.arch,w.sp,w.live⟩,w.ptr,w.size,rfl⟩
  exact ⟨path,⟨rfl,w.work,w.lo,w.hi,w.total,w.size,w.fixed,w.frame,w.stored⟩,arg,
    header_entry o.space arg (slice o.space (space_header r)) m⟩

end Discv5.NodesSend.ARM64
