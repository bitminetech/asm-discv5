import ImportedProofs.Discv5LookupStart.Space

namespace Discv5.LookupStart
open RequestDispatch
open SendMessage (Layout Within offset_within)
open Crypto.Baseline (Address Region)
open LookupAdvance (Identified Peers StateAt LookupEdit lookupArea candidateArea lookup_inside)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

open SendMessage (offsets_apart)

def band (l : Layout) (k : Fin 4) (off width : Nat) := atOffset (lookupArea l k) off width

structure Prepared (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input)
    (code : Address → Prop) (k : Fin 4) (src : Address) (m : Memory) : Prop where
  hit : vacant i = some k
  state : StateAt l d (reserve l code) i.free m
  table : Table l i book m
  target : Identified m src i.target
  found : m.read64 ((lookupArea l k).base+40) = 0
  size : m.read64 ((lookupArea l k).base+48) = 0

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input}
  {m t : Memory} {src q : Address} {code : Address → Prop} {k : Fin 4} {off width : Nat}

theorem band_inside (v : l.Valid d) (k : Fin 4) (fit : off+width ≤ 1848) (pos : 0 < width) :
    Within (band l k off width) l.stateArea :=
  (offset_within (lookup_inside v k).1 fit pos).trans (lookup_inside v k)

theorem active_inside (v : l.Valid d) (k : Fin 4) :
    Within ⟨(lookupArea l k).base+32,8⟩ l.stateArea :=
  band_inside (off := 32) (width := 8) v k (by decide) (by decide)

theorem Before.clear (s : Before l i book d code src m)
    (hit : vacant i = some k) (source : Source l src code)
    (clear : ∀ j < 1848, t.read8 ((lookupArea l k).base+BitVec.ofNat 64 j) = 0)
    (e : Mutation l (lookupArea l k) m t)
    (keep : ∀ q, code q → t.read8 q = m.read8 q) : Prepared l i book d code k src t := by
  obtain ⟨state,table⟩ := e.preserved ⟨(lookup_inside s.state.space.valid k).1,fun _ h => h⟩ s.state s.table
  have word (off : Nat) (bound : off+8 ≤ 1848) :
      t.read64 ((lookupArea l k).base+BitVec.ofNat 64 off) = 0 := by
    apply get_word
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add,clear (off+j) (by omega)]
    simp
  refine ⟨hit,state,table,?_,word 40 (by decide),word 48 (by decide)⟩
  intro j hj
  have b := mem_byte source.valid hj
  apply Eq.trans _ (s.target j hj)
  rcases source.input _ b with data | text
  · exact e _ (.inl data) fun bad => source.apart k _ ⟨b,bad⟩
  · exact keep _ text

theorem Prepared.fields (s : Prepared l i book d code k src m)
    (dst : Identified t q i.target)
    (e : Mutation l (band l k off width) m t)
    (fit : off+width ≤ 40) (pos : 0 < width) : Prepared l i book d code k q t := by
  have sub := lookup_inside s.state.space.valid k
  have area : Within (band l k off width) (lookupArea l k) :=
    offset_within sub.1 (by change off+width ≤ 1848; omega) pos
  obtain ⟨state,table⟩ := e.preserved area s.state s.table
  have last : Within (band l k 40 16) (lookupArea l k) :=
    offset_within sub.1 (by change 40+16 ≤ 1848; decide) (by decide)
  have sep : (band l k off width).Disjoint (band l k 40 16) :=
    offsets_apart sub.1 fit (by change 40+16 ≤ 1848; decide) pos (by decide)
  have same : SameBytes m t (band l k 40 16) :=
    ⟨last.1,fun a b => e a (.inl (sub.2 a (last.2 a b))) fun bad => sep a ⟨bad,b⟩⟩
  have size := same.word 8 (by change 8+8 ≤ 16; decide)
  change t.read64 ((lookupArea l k).base+40+8) = m.read64 ((lookupArea l k).base+40+8) at size
  rw [BitVec.add_assoc] at size
  exact ⟨s.hit,state,table,dst,(same.first (by change 8 ≤ 16; decide)).trans s.found,size.trans s.size⟩

theorem Prepared.copy (s : Prepared l i book d code k src m)
    (bytes : ∀ j < 32, t.read8 ((lookupArea l k).base+BitVec.ofNat 64 j) = m.read8 (src+BitVec.ofNat 64 j))
    (e : Mutation l ⟨(lookupArea l k).base,32⟩ m t) :
    Prepared l i book d code k (lookupArea l k).base t := by
  apply s.fields (off := 0) (width := 32) (fun j hj => (bytes j hj).trans (s.target j hj)) _ (by decide) (by decide)
  simpa only [band,atOffset,BitVec.add_zero] using e

theorem Prepared.activate (s : Prepared l i book d code k (lookupArea l k).base m)
    (write : Store l (reserve l code) m t ((lookupArea l k).base+32) 8 1) :
    Scanned l i book d (reserve l code) k 0 t := by
  have g := s.state.space
  have e := write.edit (active_inside g.valid k).1
  have sep : (band l k 0 32).Disjoint (band l k 32 8) :=
    offsets_apart (lookup_inside g.valid k).1 (by decide) (by change 32+8 ≤ 1848; decide) (by decide) (by decide)
  have read : SameBytes m t (band l k 0 32) :=
    e.field g (band_inside g.valid k (by decide) (by decide)) sep
  have dst : Identified t (lookupArea l k).base i.target := by
    intro j hj
    have b := read.octet j hj
    simp only [band,atOffset,BitVec.add_zero] at b
    exact b.trans (s.target j hj)
  have next := s.fields (off := 32) (width := 8) dst
    (fun a b => e a (g.data b).1 (g.data b).2.2) (by decide) (by decide)
  exact ⟨s.hit,next.state,next.table,dst,write.word,next.found,Filled.empty next.size⟩

end Discv5.LookupStart
