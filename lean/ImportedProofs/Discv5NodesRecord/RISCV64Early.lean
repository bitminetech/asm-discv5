import ImportedProofs.Discv5NodesRecord.RISCV64Front
import ImportedProofs.Discv5NodesRecord.RISCV64Exit
import Proofs.Discv5NodesRecordRISCV64Outer

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack OwnsPhysical Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

/-- A return that neither changes the table nor publishes an action. -/
structure Dropped (l : Layout) (p : Placement) (s t : Machine) (q : Request) : Prop where
  restored : Restored p s t
  outer : Outer l p s t
  same : Unchanged l (reader p t) (reader p s)
  reference_eq : reference decompressKey verifySignature (inputAt l (reader p s) q) l.descriptor =
    ignored (inputAt l (reader p s) q)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {t u : Machine}

theorem saved_only (_v : l.Valid) (_h : HeaderEntry l p s base)
    (sep : ∀ a b, FixedByte l a → (stack s).Contains b → p.physical a ≠ p.physical b)
    (frame : ∀ b : Address, ¬OwnsPhysical p s b → t.mem[b.toNat]? = s.mem[b.toNat]?) :
    Outer l p s t ∧ Unchanged l (reader p t) (reader p s) := by
  constructor
  · exact fun a _ apart => frame a (fun ⟨b,hb,eq⟩ => apart b hb eq)
  · intro a hit
    have eq := frame (p.physical a) (fun ⟨b,hb,eq⟩ => sep a b hit hb eq)
    exact congrArg (fun o : Option (BitVec 8) => o.getD 0) eq

theorem short_bytes (v : l.Valid) (h : HeaderEntry l p s base)
    (sep : ∀ a b, FixedByte l a → (stack s).Contains b → p.physical a ≠ p.physical b)
    {b : ByteArray} (kind : l.descriptor = .bytes b) :
    ∃ t, BodyReplay base (link s) s (prefixTrace l s base ++ exitTrace s base) t ∧
      (prefixTrace l s base ++ exitTrace s base).length ≤ 68 ∧
      (∀ q, Dropped l p s t q) := by
  obtain ⟨ref,t,path,live,pc,_,sp,saved,frame,bound⟩ := skip v h kind
  obtain ⟨outer,same⟩ := saved_only v h sep frame
  exact ⟨t,path,by omega,fun q => ⟨⟨live,pc,sp,saved⟩,outer,same,ref _ _ _⟩⟩

theorem short_large (v : l.Valid) (h : HeaderEntry l p s base)
    (sep : ∀ a b, FixedByte l a → (stack s).Contains b → p.physical a ≠ p.physical b)
    (length : mappedBytes (view p s) (l.item.base+16#64) 8 = d.length)
    (big : 300 < (total d.length).toNat) :
    ∃ t, BodyReplay base (link s) s (inspectTrace l s base d.length ++ exitTrace s base) t ∧
      (inspectTrace l s base d.length ++ exitTrace s base).length ≤ 68 ∧
      (∀ q, Dropped l p s t q) := by
  obtain ⟨ref,t,path,live,pc,_,sp,saved,frame,bound⟩ := large v h d length big
  obtain ⟨outer,same⟩ := saved_only v h sep frame
  exact ⟨t,path,by omega,fun q => ⟨⟨live,pc,sp,saved⟩,outer,same,ref _ _ _⟩⟩

end Discv5.NodesRecord.RISCV64
