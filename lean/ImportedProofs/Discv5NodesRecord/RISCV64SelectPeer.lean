import ImportedProofs.Discv5NodesRecord.RISCV64Choice

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

variable {g : LookupLoad l p base s} {w : WriteLoad d p base s}

theorem record_run (resume : Buffered d p base s u r 116)
    (e : FrontLoad d p base s linked) (g : LookupLoad l p base s)
    (init : Initial l (reader p s) q) (forward : Forward (inputAt l (reader p s) q) r)
    (before : Unchanged l (reader p u) (reader p s)) {idx : Nat} (slot : l.lookupIndex = some idx)
    (unseen : seenAt l (reader p u) = false) :
    ∃ t emitted inserted, RecordRun d r g u t emitted inserted := by
  have run := resume.promote e g init forward before slot unseen
  unfold RecordRun
  generalize sendEmit l base u = start at run ⊢
  obtain ⟨entry,b,events,path,done,bound,afterEmit,kept,identity,result,buf,cap,used,limit,row,
    countedPath,afterCount,frame,update,child,t,insertions,tail,ins,len,next,prior,rows,active,_⟩ := run
  exact ⟨t,events,insertions,entry,b,path,done,bound,afterEmit,kept,identity,result,buf,cap,used,
    limit,row,countedPath,afterCount,frame,update,child,tail,ins,len,next,prior,rows,active⟩

theorem Buffered.select_peer (resume : Buffered d p base s u r 111)
    (e : FrontLoad d p base s linked) (w : WriteLoad d p base s)
    (init : Initial l (reader p s) q) (forward : Forward (inputAt l (reader p s) q) r)
    (before : Unchanged l (reader p u) (reader p s)) :
    ∃ history out, Selection r w u history out := by
  obtain ⟨path,mem,same,choice⟩ :=
    resume.choose_lookup e.header e.returnSite e.valid before forward
  rcases choice with ⟨slot,next,_⟩ | ⟨idx,slot,search⟩
  · exact ⟨_,_,path,mem,same,.absent slot next⟩
  let grants := w.lookup idx slot
  have run := Buffered.inspect init same forward search e.valid e.header e.returnSite slot
    grants.findPC grants.stackApart grants.find
  obtain ⟨entry,b,trace,send,done,bound,prior,word,value,seen,test,kept,stable,decision⟩ := run
  have visit : SearchRun grants (lookupBranch base l.lookup u) (findBranch base word b) trace :=
    ⟨entry,b,send,done,bound,prior,word,value,seen,rfl,test,kept,stable⟩
  rcases decision with ⟨next,known,_⟩ | ⟨fresh,unseen⟩
  · exact ⟨_,_,path,mem,same,.known slot search visit next known⟩
  obtain ⟨t,emitted,inserted,recorded⟩ := record_run fresh e grants init forward stable slot unseen
  exact ⟨_,_,path,mem,same,.fresh slot search visit fresh unseen recorded⟩

end Discv5.NodesRecord.RISCV64
