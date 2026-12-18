import ImportedProofs.Discv5HandleMessage.ARM64Ambient

namespace Discv5.HandleMessage.ARM64
open Arm64
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1650000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open Rlp.ARM64 (decodeWorld decode_nonempty_scan)
open Crypto.Baseline (Authority Preserves Region)
open Rlp.Baseline (Placement Event)
open Rlp.Layout (Call)
open Crypto.ARM64.Imported (nonvolatile)

variable {pl : Placement} {auth : Authority} {t : State} {events : List Event}
  {peer : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}

/-- The scheduled supplier exposes the nonvolatile register file and SIMD
    registers. Obtain the other platform registers from the same path. -/
theorem scheduled_platform {encoded items : Region} {off : Nat}
    (entry : Rlp.Baseline.Entry Rlp.ARM64.target .decode (.decode encoded items off body) pl auth s)
    (positive : 0 < body.size)
    (keep : Preserves (pl.footprint (.decode encoded items off body)) peer)
    (run : Rlp.ARM64.target.run pl auth peer (Call.decode encoded items off body).instructionBound s =
      some (t,events)) :
    t.fpsr = s.fpsr ∧ t.tpidrEl0 = s.tpidrEl0 := by
  let w := decodeWorld entry
  obtain ⟨u,tr,path,steps,_,_,final⟩ := decode_nonempty_scan entry positive
  obtain ⟨exit,pc,_⟩ := final.exit
  obtain ⟨serial,tail,ends⟩ := exit.returns pc final.mapped final.live w.code
  have link : u.readReg64 .x30 = pl.returnAddress :=
    (show u.readReg64 .x30 = s.readReg64 .x30 from congrFun final.saved ⟨12,by decide⟩).trans
      entry.2.2.2.2.savedLink
  have tailPath := ends.path
  rw [link] at tailPath
  have bound : (tr++tail).length ≤ (Call.decode encoded items off body).instructionBound := by
    simp [Call.instructionBound,ends.steps]; omega
  have closed := path.close tailPath
  have same := path_platform closed
  obtain ⟨out,scheduled,cpu,_⟩ := closed.scheduled keep 0 _ bound s rfl (fun _ _ => rfl)
  have eq : t = out := (Prod.mk.inj (Option.some.inj (run.symm.trans scheduled))).1
  subst t
  have flags := congrArg State.fpsr cpu
  have thread := congrArg State.tpidrEl0 cpu
  exact ⟨flags.symm.trans same.1,thread.symm.trans same.2⟩

theorem parser_abi {size : RLPDecode.Site.admits .message body}
    (entry : Rlp.Baseline.Entry Rlp.ARM64.target .decode (decoder l body size).call pl auth s)
    (keep : Preserves (pl.footprint (decoder l body size).call) peer)
    (run : Rlp.ARM64.target.run pl auth peer (2048 * (1+body.size)) s = some (t,events))
    (ret : Rlp.ARM64.target.returned pl s t) : OnPong.ARM64.Returned s t := by
  have ambient := scheduled_platform (encoded := (encodedArea l)) (items := OnPong.itemsArea l)
    (off := 24) (body := body) entry size.1 keep run
  obtain ⟨live,pc,sp,saved,vec⟩ := (show Rlp.ARM64.returned pl s t from ret)
  have x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := congrFun saved ⟨0,by decide⟩
  refine ⟨pc.trans entry.2.2.2.2.savedLink.symm,sp,live,?_,Prod.ext vec
    (Prod.ext ambient.1 (Prod.ext ambient.2 x18))⟩
  intro r lo hi
  have same := congrFun saved ⟨r.toNat-18,by omega⟩
  have idx : BitVec.ofNat 5 (18 + (r.toNat-18)) = r := by
    rw [show 18 + (r.toNat-18) = r.toNat by omega]
    simp
  simp only [nonvolatile,idx] at same
  exact same

end Discv5.HandleMessage.ARM64
