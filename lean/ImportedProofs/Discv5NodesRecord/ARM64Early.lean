import ImportedProofs.Discv5NodesRecord.ARM64Front
import ImportedProofs.Discv5NodesRecord.ARM64Exit
import Proofs.Discv5NodesRecordARM64Outer

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

/-- A return that neither changes the table nor publishes an action. -/
structure Dropped (l : Layout) (s t : State) (q : Request) : Prop where
  restored : Restored s t
  outer : Outer l s t
  permissions : ∀ a, t.mem.perm a = s.mem.perm a
  same : Unchanged l (reader t) (reader s)
  reference_eq : reference decompressKey verifySignature (inputAt l (reader s) q) l.descriptor =
    ignored (inputAt l (reader s) q)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {t u : State}

theorem saved_only (v : l.Valid) (_h : HeaderEntry l s)
    (frame : ∀ a, ¬l.saved.Contains a → t.mem.cells a = s.mem.cells a) :
    Outer l s t ∧ Unchanged l (reader t) (reader s) := by
  constructor
  · exact fun a _ out => frame a (fun hit => out ((Layout.stack_partition v).1.2 a hit))
  · intro a hit
    have fixed : FixedByte l a := hit
    have out : ¬l.saved.Contains a :=
      fun k => (fixed.data v).stack v ((Layout.stack_partition v).1.2 a k)
    change t.mem.read8 a = s.mem.read8 a
    rw [Memory.read8,Memory.read8,frame a out]

theorem short_bytes (v : l.Valid) (h : HeaderEntry l s)
    {b : ByteArray} (kind : l.descriptor = .bytes b) :
    ∃ t, Replay s.pc (continuation s) s (prefixTrace l s ++ finishTrace s) t ∧
      (prefixTrace l s ++ finishTrace s).length ≤ 68 ∧
      (∀ q, Dropped l s t q) := by
  obtain ⟨ref,t,path,pc,sp,live,_,saved,fixed,platform,frame,perm,bound⟩ := skip v h kind
  obtain ⟨outer,same⟩ := saved_only v h frame
  exact ⟨t,path,by omega,fun q => ⟨⟨pc,sp,live,saved,fixed,platform⟩,outer,perm,same,ref _ _ _⟩⟩

theorem short_large (v : l.Valid) (h : HeaderEntry l s)
    (grant : s.mem.canRead (l.item.base+16#64) 8 = true)
    (length : s.mem.read64 (l.item.base+16#64) = d.length)
    (big : 300 < (total d.length).toNat) :
    ∃ t, Replay s.pc (continuation s) s (inspectTrace l s d.length ++ finishTrace s) t ∧
      (inspectTrace l s d.length ++ finishTrace s).length ≤ 68 ∧
      (∀ q, Dropped l s t q) := by
  obtain ⟨ref,t,path,pc,sp,live,_,saved,fixed,platform,frame,perm,bound⟩ := large v h d grant length big
  obtain ⟨outer,same⟩ := saved_only v h frame
  exact ⟨t,path,by omega,fun q => ⟨⟨pc,sp,live,saved,fixed,platform⟩,outer,perm,same,ref _ _ _⟩⟩

end Discv5.NodesRecord.ARM64
