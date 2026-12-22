import ImportedProofs.Secp256k1Sign.WhoGenerated

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open SendMessage (Generator Within Changes offset_within)
open SendMessage.Layout (cursor_inside seed_regions)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 900000
set_option maxRecDepth 28000

variable {i : Input} {m n : Memory} {stack : Region} {site : Sample}

theorem entropy_start (v : i.layout.Valid i.send) (valid : i.Valid)
    (same : ∀ p, held i p → m.read8 p = i.mem.read8 p) :
    Generator m i.layout i.send (Sample.key.before i) := by
  have key := (seed_regions v).1
  have cursor := cursor_inside v
  refine ⟨fun k => ?_,?_⟩
  · exact (same _ (.inl (key.2 _ (caller_region_contains_offset _ key.1 k.val k.isLt)))).trans
      (valid.core.random.seed k)
  · apply Eq.trans _ valid.core.random.cursor
    exact PacketEncode.read64_agrees (fun b hb =>
      same _ (.inl (cursor.2 _ (caller_region_contains_offset _ cursor.1 b hb))))

theorem Sample.Effect.generator (e : site.Effect i (held i) stack m n)
    (v : i.layout.Valid i.send) (sub : Within stack i.layout.stack)
    (g : Generator m i.layout i.send (site.before i)) :
    Generator n i.layout i.send (site.next i) := by
  have room := v.room
  have bounds := site.bounds
  have dst : Within (site.region i) i.layout.scratch :=
    offset_within v.scratch.1 (by omega) bounds.2.1
  obtain ⟨key,away,_⟩ := seed_regions v
  apply e.resume g
  intro k
  have hit := caller_region_contains_offset _ key.1 k.val k.isLt
  have state := key.2 _ hit
  refine ⟨.inl state,?_⟩
  rintro (frame|counter|out)
  · exact off_stack v sub (.inl state) frame
  · exact away _ ⟨hit,counter⟩
  · exact v.stateScratch _ ⟨state,dst.2 _ out⟩

theorem entropy_kept {count} (v : i.layout.Valid i.send)
    (g : Generator m i.layout i.send count)
    (same : ∀ p, i.layout.seed.Contains p ∨ i.layout.cursor.Contains p →
      n.read8 p = m.read8 p) : Generator n i.layout i.send count := by
  have key := (seed_regions v).1
  have cursor := cursor_inside v
  refine ⟨fun k => ?_,?_⟩
  · exact (same _ (.inl (caller_region_contains_offset _ key.1 k.val k.isLt))).trans (g.seed k)
  · apply Eq.trans _ g.cursor
    exact PacketEncode.read64_agrees (fun b hb =>
      same _ (.inr (caller_region_contains_offset _ cursor.1 b hb)))

end Discv5.OnWhoareyou
