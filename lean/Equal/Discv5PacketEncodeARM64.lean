import Requirements.Discv5PacketEncodeARM64
import ImportedProofs.Discv5PacketEncode.ARM64RunEnd
import Equal.Discv5CopyARM64
import Equal.Discv5StoreBEARM64

namespace ARM64.discv5_packet_encode
open Discv5.Baseline Discv5.PacketEncode Discv5.PacketEncode.ARM64

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem equal : Equal Discv5.PacketEncode.ARM64.requirements := by
  have copy := ARM64.discv5_copy.equal
  have store := ARM64.discv5_store_be.equal
  constructor
  · intro p calls l f i text peer tick s entry tr t run
    exact (run.correct entry copy store).2
  · intro p calls l f i text peer tick s entry tr t run
    exact (run.correct entry copy store).1
  · refine ⟨copy.memorySafety,store.memorySafety,?_,?_,?_⟩
    · intro base l i a call env args sizes
      exact mask_run call env args sizes
    · intro base l i a call env args sizes non
      exact seal_run call env args sizes non
    · intro p calls l f i text peer tick s entry tr t run
      exact ⟨run.parent_safe entry,run.loans entry⟩
  · intro p calls l f i text peer tick s entry
    obtain ⟨tr,t,run,_⟩ := entry.run copy store peer tick
    refine ⟨⟨tr,t,run⟩,?_,fun _ _ path => path.bounded entry⟩
    rw [Frame.depth,Frame.linkSize,entry.arch]
    decide
  · refine ⟨copy.concurrency,store.concurrency,?_⟩
    intro p calls l f i text peer tick s entry tr t run
    exact run.race_free entry
  · refine ⟨?_,?_,?_⟩
    · intro base p calls l f i i' a b text peer peer' tick tick' s t u v events events' left right
      exact left.fetches_eq right
    · intro base p calls l f i i' a b text peer peer' tick tick' s t u v events events' left right
      exact left.fetches_eq right
    · intro p calls l f i i' text peer peer' tick tick' s u entry other place flag message tr tr' t v left right
      exact left.observe_eq copy store entry other place flag message right
  · intro p calls l f i i' text peer peer' tick tick' s u entry other place flag message tr tr' t v left right
    have choice : l.statusChoice i = l.statusChoice i' := by
      rw [Layout.statusChoice,Layout.statusChoice,flag,message]
    obtain ⟨_,code,ok⟩ := (left.correct entry copy store).2
    obtain ⟨_,code',ok'⟩ := (right.correct other copy store).2
    refine ⟨?_,choice⟩
    rw [code,code',ok.checked,ok'.checked,choice]
  · refine ⟨fun _ _ => code_timing,copy.timing,store.timing,?_,?_,?_⟩
    · intro base link l f i j a b u v left right one two extents sizes other header envU envV profile
      exact mask_timing left right one two extents sizes other header envU envV profile
    · intro base link l f i j a b u v left right one two body header envU envV profile
      exact seal_timing left right one two body header envU envV profile
    · intro cost p calls l f i i' text peer peer' tick tick' s u entry other place flag message
        tr tr' t v left right
      exact left.cost_eq cost copy store entry other place flag message right
  · intro p calls l f i text peer tick s entry tr t run
    obtain ⟨_,_,ok⟩ := (run.correct entry copy store).2
    exact ⟨ok.shared,ok.unchanged,fun bad => ok.failure (fun zero => bad (ok.checked.symm.trans zero))⟩

end ARM64.discv5_packet_encode
