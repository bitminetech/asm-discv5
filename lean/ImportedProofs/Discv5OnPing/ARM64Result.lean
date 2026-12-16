import ImportedProofs.Discv5OnPing.ARM64Ready

namespace Discv5.OnPing.ARM64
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
    (keep.registers 20 (by decide)).trans ready.endpoint,?_,abi.2.2.1,ptr,frame,stored⟩
  refine Eq.trans ?_ ready.fixed
  have e := congrArg State.vregs keep.ambient
  have f := congrArg State.fpsr keep.ambient
  have g := congrArg State.tpidrEl0 keep.ambient
  exact Prod.ext e (Prod.ext f (Prod.ext g (keep.registers 18 (by decide))))

theorem Prepared.bytes {j : Site} {xs}
    (o : Start l i r code initial) (ready : Prepared l r code initial j (mid r) s)
    (args : BytesArgs l r s)
    (bound : (mid r).length + r.ipBytes.length ≤ (response r).payload.length)
    (entry : RLPBytes.ARM64.Entry s)
    (run : RLPBytes.ARM64.Completed s t xs) :
    Writing l r code initial j ((mid r) ++ r.ipBytes) t := by
  have abi := links.bytes.abi s t xs entry run
  have keep := abi.2.2.2
  obtain ⟨ptr,put⟩ := bytes_effect links.bytes args (slice o.space bound) entry run
  have frame := ready.frame.trans (put.frame o.space bound)
  have stored := put.stored o.space bound ready.stored
  refine ⟨abi.1.trans ready.back,abi.2.1.trans args.sp,(keep.registers 28 (by decide)).trans ready.work,
    (keep.registers 20 (by decide)).trans ready.endpoint,?_,abi.2.2.1,ptr,frame,stored⟩
  refine Eq.trans ?_ ready.fixed
  have e := congrArg State.vregs keep.ambient
  have f := congrArg State.fpsr keep.ambient
  have g := congrArg State.tpidrEl0 keep.ambient
  exact Prod.ext e (Prod.ext f (Prod.ext g (keep.registers 18 (by decide))))

end Discv5.OnPing.ARM64
