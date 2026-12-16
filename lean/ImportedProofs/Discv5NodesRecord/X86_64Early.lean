import ImportedProofs.Discv5NodesRecord.X86_64Front
import ImportedProofs.Discv5NodesRecord.X86_64Exit
import Proofs.Discv5NodesRecordX86_64Outer

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

/-- A return that neither changes the table nor publishes an action. -/
structure Dropped (l : Layout) (s t : Cpu) (q : Request) : Prop where
  restored : Restored s t
  outer : Outer l s t
  same : Unchanged l (reader t) (reader s)
  reference_eq : reference decompressKey verifySignature (inputAt l (reader s) q) l.descriptor =
    ignored (inputAt l (reader s) q)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {t u : Cpu}

theorem saved_only (v : l.Valid) (_h : HeaderEntry l s)
    (frame : ∀ a, ¬l.saved.Contains a → t.mem.read a = s.mem.read a) :
    Outer l s t ∧ Unchanged l (reader t) (reader s) := by
  constructor
  · exact fun a _ out => frame a (fun hit => out ((Layout.stack_partition v).1.2 a hit))
  · intro a hit
    have fixed : FixedByte l a := hit
    have out : ¬l.saved.Contains a :=
      fun k => (fixed.data v).stack v ((Layout.stack_partition v).1.2 a k)
    exact frame a out

theorem short_bytes (v : l.Valid) (h : HeaderEntry l s)
    {b : ByteArray} (kind : l.descriptor = .bytes b) :
    ∃ t, Replay s.rip (continuation s) s (prefixTrace l s ++ finishTrace s) t ∧
      (prefixTrace l s ++ finishTrace s).length ≤ 68 ∧
      (∀ q, Dropped l s t q) := by
  obtain ⟨ref,t,path,pc,sp,live,_,saved,platform,frame,bound⟩ := skip v h kind
  obtain ⟨outer,same⟩ := saved_only v h frame
  exact ⟨t,path,by omega,fun q => ⟨⟨pc,sp,live,saved,platform_of_node platform⟩,outer,same,ref _ _ _⟩⟩

theorem short_large (v : l.Valid) (h : HeaderEntry l s)
    (short : canonical (sitePC s.rip 21) = true)
    (length : s.mem.readSize .q (l.item.base+16#64) = d.length)
    (big : 300 < (total d.length).toNat) :
    ∃ t, Replay s.rip (continuation s) s (inspectTrace l s d.length ++ finishTrace s) t ∧
      (inspectTrace l s d.length ++ finishTrace s).length ≤ 68 ∧
      (∀ q, Dropped l s t q) := by
  obtain ⟨ref,t,path,pc,sp,live,_,saved,platform,frame,bound⟩ := large v h d short length big
  obtain ⟨outer,same⟩ := saved_only v h frame
  exact ⟨t,path,by omega,fun q => ⟨⟨pc,sp,live,saved,platform_of_node platform⟩,outer,same,ref _ _ _⟩⟩

end Discv5.NodesRecord.X86_64
