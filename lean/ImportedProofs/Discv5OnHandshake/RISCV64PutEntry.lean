import ImportedProofs.Discv5OnHandshake.RISCV64PutRAM

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open SessionPut.RISCV64
open SessionFind.RISCV64 (statePointer context)
open LogDistance.RISCV64 (Machine link)
open Bucket.RISCV64 (Placement view savedGpr)
open PacketEncode.RISCV64 (ramView view_word)
open OnMessagePacket (local_slice callSP)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Machine} {p : Placement}

theorem put_boundary (v : l.Valid d) (layout : PutLayout p s l)
    (args : PutArgs l s) (data : Cache l i (ramView p s))
    (host : PutRAM p s l base) : Boundary p s base := by
  obtain ⟨slot,reads,writes,apart⟩ := put_permissions v layout args data
  refine ⟨host.user,host.profile,host.dataProfile,host.fetchRAM,
    fun t st a hit => host.bytesRAM t st a (reads _ hit),
    fun t st a hit => host.wordRAM t st a (fun j hj => reads _ (hit j hj)),
    fun t st a hit => host.writeByte t st a (slot _ hit),
    fun t st a hit => host.writeWord t st a (fun j hj => writes _ (hit j hj)),
    fun t st a hit => host.address t st a (reads _ hit),host.execGrant,
    fun a hit => host.readGrant a (reads _ hit),fun a hit => host.writeGrant a (writes _ hit),
    ?_,fun a hit => host.contiguous a (fun j hj => writes _ (hit j hj)),?_,?_⟩
  · intro a h
    exact host.ordinary a (h.imp_right fun dataAt => dataAt.imp (reads a) (writes a))
  · rintro a b (code|imm) w
    · exact host.code _ _ code (writes _ w)
    · intro clash
      have eq := host.distinct a b (.inl (reads _ (.inl imm))) (writes _ w) clash
      exact apart a imm (eq.symm ▸ w)
  · exact fun a b ha hb => host.distinct a b (.inl (.inr (writes _ ha))) (writes _ hb)

structure PutHost (p : Placement) (s : Machine) (l : Layout) (base ret : Word) : Prop where
  aligned : base.toNat % 4 = 0
  below : 6080 ≤ base.toNat
  callerValid : (SessionPut.RISCV64.callerCode base).Valid
  callerLoaded : CodeLoaded p s base
  findLoaded : SessionFind.RISCV64.Loaded p s (findTarget base)
  equalLoaded : Model.ByteEqual.RISCV64.ImageMapped (view p s)
    (SessionFind.RISCV64.target (findTarget base))
  copyLoaded : Copy.RISCV64.CodeLoaded (copyPlacement p) (copyTarget base) s
  linkAligned : ret.toNat % 2 = 0
  linkExecutable : p.executable ret
  linkApart : ¬InputCode base ret ∧ ∀ i < 4, ¬l.stack.Contains (ret + BitVec.ofNat 64 i)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  ram : PutRAM p s l base

theorem put_entry (v : l.Valid d) (call : AtChild base l q .put s) (work : q.work = l.scratch.base)
    (data : Cache l i (ramView p s))
    (host : PutHost p s l (childPC base (targetChild .put)) (sitePC base (resumeSite .put))) :
    Entry p s (childPC base (targetChild .put)) := by
  have args := put_args call work
  have layout := put_layout call args data
  have area := put_areas v
  have ret : link s = sitePC base (resumeSite .put) := by simp only [link,call.link,Option.getD_some]
  refine ⟨call.pc,host.aligned,host.below,host.callerValid,host.callerLoaded,host.findLoaded,
    host.equalLoaded,host.copyLoaded,by rw [layout.sp]; exact call.sp,
    by rw [layout.sp]; exact call.aligned,(local_slice (depth := 224) v (by decide) layout.sp).1,
    by rw [layout.work]; exact args.work,by rw [layout.id]; exact args.id,
    by rw [layout.ep]; exact args.ep,by rw [layout.write]; exact args.write,
    by rw [layout.read]; exact args.read,by rw [layout.work]; exact area.room,
    by rw [layout.state]; exact area.tableBound,?_,?_,?_,?_,
    by rw [layout.work]; exact v.scratch.2,by rw [layout.tab]; exact area.tableAligned,
    by rw [layout.write]; exact area.writeAligned,by rw [layout.read]; exact area.readAligned,
    ?_,by rw [ret]; exact call.link,by rw [ret]; exact host.linkAligned,
    by rw [ret]; exact host.linkExecutable,?_,host.saved,put_boundary v layout args data host.ram⟩
  · change (Baseline.Region.mk (needle s) 32).Valid
    rw [layout.id]
    exact area.id.1
  · change (Baseline.Region.mk (endpoint s) 32).Valid
    rw [layout.ep]
    exact area.endpoint.1
  · rw [writeKeyLoan,layout.write]
    exact area.write.1
  · rw [readKeyLoan,layout.read]
    exact area.read.1
  · intro a hit
    have st := layout.stack_in v hit
    have noInput (h) := (layout.inputs v a h).elim
      (fun sc => v.stackScratch a ⟨st,sc⟩) (fun state => v.stackState a ⟨st,state⟩)
    exact ⟨fun code => host.ram.code a a code (.inl st) rfl,fun h => noInput (.inl h),
      fun h => noInput (.inr (.inl h)),fun h => noInput (.inr (.inr (.inl h))),
      fun h => noInput (.inr (.inr (.inr h)))⟩
  · rw [ret]
    exact ⟨host.linkApart.1,fun j hj h => host.linkApart.2 j hj (layout.stack_in v h)⟩

end Discv5.OnHandshake.RISCV64
