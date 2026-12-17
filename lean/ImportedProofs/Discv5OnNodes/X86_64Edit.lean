import ImportedProofs.Discv5OnNodes.X86_64Known

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

open SendMessage (Within)
open Crypto.Baseline (Region)

theorem write_hold {u v : Arm64.Memory} {w : Word} (g : Bounds l code)
    (area : Within (Region.mk q n) l.stateArea)
    (write : Store l (reserve l code) u v q n w) :
    ∀ z, borrow l code z → v.read8 z = u.read8 z := by
  intro z hit
  apply write.outside z (g.held hit).1
  intro k hk eq
  subst z
  exact g.apart _ hit (.inl (area.2 _ (in_word area.1 hk)))

theorem free_store (o : Start l i d code initial)
    (area : Within (Region.mk q n) l.stateArea) :
    ∀ k < n, ¬ (callerCode initial).Contains (q + num k) :=
  fun _ hk hit => o.envelope.apart _ (.inl (o.image _ hit)) (.inl (area.2 _ (in_word area.1 hk)))

theorem edit1 (o : Start l i d code initial) (w : Word) (next : Address)
    (area : Within (Region.mk q 1) l.stateArea)
    {before : Address} (h : Pinned l code initial before s) :
    Store l (reserve l code) (byteView s.mem) (byteView (putOctet s next q w).mem) q 1 w ∧
    Pinned l code initial next (putOctet s next q w) := by
  have patch : Store l (reserve l code) (byteView s.mem) (byteView (putOctet s next q w).mem) q 1 w :=
    RequestDispatch.X86_64.store1 s.mem q w
  have keep := write_hold o.envelope area patch
  exact ⟨patch,⟨rfl,h.sp,h.work,h.fixed,h.live,
    fun z hit => (keep z (hit.imp_right And.left)).trans (h.frame z hit)⟩⟩

theorem edit8 (o : Start l i d code initial) (w : Word) (next : Address)
    (area : Within (Region.mk q 8) l.stateArea)
    {before : Address} (h : Pinned l code initial before s) :
    Store l (reserve l code) (byteView s.mem) (byteView (putWord s next q w).mem) q 8 w ∧
    Pinned l code initial next (putWord s next q w) := by
  have patch : Store l (reserve l code) (byteView s.mem) (byteView (putWord s next q w).mem) q 8 w :=
    RequestDispatch.X86_64.store8 s.mem q w
  have keep := write_hold o.envelope area patch
  exact ⟨patch,⟨rfl,h.sp,h.work,h.fixed,h.live,
    fun z hit => (keep z (hit.imp_right And.left)).trans (h.frame z hit)⟩⟩

end Discv5.OnNodes.X86_64
