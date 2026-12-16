import ImportedProofs.Discv5OnPing.Source

namespace Discv5.OnPing
open Crypto.Baseline (Address Region)
open SendMessage (Layout Input Word Within)
open Arm64 (Memory)

def mid (r : Request) := r.idBytes ++ r.seqBytes
def tail (r : Request) := mid r ++ r.ipBytes

theorem space_seq (r : Request) :
    r.idBytes.length + r.seqBytes.length ≤ (response r).payload.length := by
  rw [payload_size]; omega

theorem space_ip (r : Request) :
    (mid r).length + r.ipBytes.length ≤ (response r).payload.length := by
  rw [mid,List.length_append,payload_size]; omega

theorem space_port (r : Request) :
    (tail r).length + r.portBytes.length ≤ (response r).payload.length := by
  rw [tail,mid,List.length_append,List.length_append,payload_size]

theorem advance (l : Layout) (a b : Id) :
    atField l a.length + BitVec.ofNat 64 b.length = atField l (a ++ b).length := by
  rw [atField,atField,List.length_append,BitVec.ofNat_add,BitVec.add_assoc]

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop} {a b : Id}

structure Slice (l : Layout) (code : Address → Prop) (a b : Id) : Prop where
  inside : Within (chunk l a b) l.scratch
  endOK : (atField l a.length).toNat + b.length < 2^64
  text : ∀ q, code q → ¬ (chunk l a b).Contains q
  stack : ∀ q, nested l q → ¬ (chunk l a b).Contains q
  source : ∀ q, (⟨sender l+16#64,16⟩ : Region).Contains q → ¬ (chunk l a b).Contains q

theorem slice (g : Space l i r code) (bound : a.length + b.length ≤ (response r).payload.length) :
    Slice l code a b := by
  have chunkIn := g.chunk_inside bound
  have inside := chunkIn.trans g.inner.source
  have fit := g.inner.input_end
  unfold MsgFinish.payloadOffset at fit
  have start := g.start
  have endOK : (atField l a.length).toNat + b.length < 2^64 := by
    rw [atField,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨inside,endOK,fun q h z => (g.text (.inl h)).2.2 (chunkIn.2 _ z),
    fun q h z => (g.data (.inr (.inl (inside.2 q z)))).2.2 h,?_⟩
  intro q hit put
  have low : (Reply.payload l).base.toNat ≤ q.toNat := (chunkIn.2 q put).1
  have high : q.toNat < (sender l+16#64).toNat + 16 := hit.2
  rw [sender,BitVec.add_assoc,BitVec.toNat_add] at high
  change q.toNat < (l.scratch.base.toNat + 48) % 2^64 + 16 at high
  omega

theorem Slice.byte (h : Slice l code a b) (j : Nat) (hj : j < b.length) :
    (chunk l a b).Contains (atField l a.length + BitVec.ofNat 64 j) :=
  Crypto.ARM64.Imported.caller_region_contains_offset _ h.inside.1 j hj

theorem Slice.length (h : Slice l code a b) : b.length ≤ 2^64 := by
  have := h.endOK
  omega

theorem Slice.area (g : Space l i r code) (h : Slice l code a b) {q : Address}
    (hit : (chunk l a b).Contains q) : footprint l code q :=
  (g.data (.inr (.inl (h.inside.2 q hit)))).1

theorem Slice.separate (h : Slice l code a b) {t : Discv5.Baseline.Region}
    (text : ∀ q, t.Contains q → code q) :
    t.Disjoint ⟨atField l a.length,b.length⟩ := by
  intro q u hit
  exact h.text q (text q u) hit

def inputAddress (l : Layout) (r : Request) : Region :=
  ⟨sender l+16#64,r.address.length⟩

theorem address_inside (v : l.Valid i) (r : Request) : Within (inputAddress l r) l.scratch := by
  have place : inputAddress l r = Layout.atOffset l.scratch 48 r.address.length := by
    unfold inputAddress Layout.atOffset sender
    rw [BitVec.add_assoc]
    rfl
  rw [place]
  exact SendMessage.offset_within v.scratch.1 (by rw [address_length]; have := v.room; split <;> omega)
    (by rw [address_length]; split <;> decide)

theorem Slice.input (h : Slice l code a b) {q : Address} (hit : (inputAddress l r).Contains q) :
    ¬ (chunk l a b).Contains q := by
  apply h.source
  refine ⟨hit.1,?_⟩
  have hi : q.toNat < (sender l+16#64).toNat + r.address.length := hit.2
  change q.toNat < (sender l+16#64).toNat + 16
  rw [address_length] at hi
  split at hi <;> omega

end Discv5.OnPing
