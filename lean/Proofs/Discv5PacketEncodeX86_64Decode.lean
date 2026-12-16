import Std.Tactic.BVDecide
import Models.Discv5PacketEncodeX86_64

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

theorem decode_call (word : BitVec 32) :
    decode (callBytes word) = some ⟨.call (.rel (word.signExtend 64)), 5⟩ := by
  have recombine :
      word.extractLsb' 24 8 ++ word.extractLsb' 16 8 ++ word.extractLsb' 8 8 ++
        word.extractLsb' 0 8 = word := by bv_decide
  change some (⟨.call (.rel ((word.extractLsb' 24 8 ++ word.extractLsb' 16 8 ++
    word.extractLsb' 8 8 ++ word.extractLsb' 0 8).signExtend 64)), 5⟩ : Instr) = _
  rw [recombine]

theorem decode_image {base : Val} {p : Children} {calls : CallWords}
    (h : Relocations base p calls) :
    (blocks calls).map decode = (instructions base p).map some := by
  simp only [blocks, instructions, List.map_cons, List.map_nil, decode_call,
    h.copyIv, h.copyProtocol, h.copyNonce, h.copySource, h.copySignature,
    h.copyKey, h.copyRecord, h.copyIdNonce, h.storeSequence, h.copyMask,
    h.ctr, h.copyIvOut, h.copyMasked, h.gcm, h.copySealed]
  rfl

theorem block_lengths (calls : CallWords) (base : Val) (p : Children) :
    (blocks calls).map List.length = (instructions base p).map Instr.len := by
  rfl

theorem encoded_extents (base : Val) (p : Children) :
    ((instructions base p).map Instr.len).scanl Nat.add 0 = offsets ++ [extent] := by
  rfl

private theorem split_exact (bs : List (List UInt8)) :
    splitBytes (bs.map List.length) bs.flatten = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.flatten_cons, splitBytes, List.take_left, List.drop_left, ih]

theorem fetch_image {base : Val} {p : Children} {calls : CallWords} {s : Cpu}
    (h : Relocations base p calls) (loaded : ImageLoaded base calls s.mem)
    (i : Site) (here : s.rip = sitePC base i) :
    fetch base s i = some (instructions base p)[i.val]! := by
  have width : widths = (blocks calls).map List.length := by rfl
  have n : i.val < (blocks calls).length := i.isLt
  have k : i.val < (instructions base p).length := i.isLt
  have eq := congrArg (fun l => l[i.val]?) (decode_image h)
  simp only [List.getElem?_map, List.getElem?_eq_getElem n, List.getElem?_eq_getElem k,
    Option.map_some, Option.some.injEq] at eq
  unfold fetch
  rw [loaded, image, width, split_exact, here]
  simp only [List.getElem?_eq_getElem n, getElem!_pos (instructions base p) i.val k]
  exact eq

end Discv5.PacketEncode.X86_64
