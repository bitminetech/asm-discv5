import Models.Discv5HandleMessageX86_64

namespace Discv5.HandleMessage.X86_64

set_option maxRecDepth 36000
set_option maxHeartbeats 18000000

/-- The instruction encodings cover the complete, exact linked native image. -/
theorem encodings_image : encodings.flatMap Prod.fst = Image.x86_64 := by
  decide +kernel

/-- Every instruction boundary decodes to its checked instruction. -/
theorem decode_at_site : ∀ i : Site,
    decode (Image.x86_64.drop offsets[i.val]!) = some (instructionAt i) := by
  decide +kernel

theorem encoded_extents :
    (instructions.map X86.Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64.length] := by
  decide +kernel

theorem fetch_site (base : X86.Val) (s : X86.Cpu) (i : Site)
    (loaded : ImageLoaded base s.mem) (here : s.rip = sitePC base i)
    (fixed : i.val ≠ 26) :
    fetch base s = some (instructionAt i) := by
  have fits : i.val < offsets.length := i.isLt
  have bounded : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
  rw [sitePC, getElem!_pos offsets i.val fits] at here
  have member : offsets[i.val] ∈ offsets := List.getElem_mem fits
  have offset : (s.rip - base).toNat = offsets[i.val] := by
    rw [here, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_trans (bounded _ member) (by decide))]
  have each := decode_at_site i
  have notCall : offsets[i.val] ≠ 114 := by
    have h : ∀ j : Site, j.val ≠ 26 → offsets[j.val]! ≠ 114 := by decide +kernel
    simpa only [getElem!_pos offsets i.val fits] using h i fixed
  unfold fetch
  rw [offset, if_neg notCall, if_pos member, loaded]
  simpa only [getElem!_pos offsets i.val fits] using each

open X86

inductive Child where
  | copy | rlp_decode | msg_field | on_ping | on_pong | on_findnode | on_nodes | on_talkreq
  deriving DecidableEq

/-- Relative to the caller image before applying the external decoder relocation. -/
def childOffset : Child → Val
  | .copy => 12240
  | .rlp_decode => -119
  | .msg_field => 144
  | .on_ping => -432
  | .on_pong => -640
  | .on_findnode => -1376
  | .on_nodes => -2176
  | .on_talkreq => -576

def childAtOffset : Nat → Option Child
  | 92 => some .copy
  | 114 => some .rlp_decode
  | 154 => some .msg_field
  | 214 => some .copy
  | 228 => some .on_ping
  | 241 => some .on_pong
  | 254 => some .on_findnode
  | 267 => some .on_nodes
  | 280 => some .on_talkreq
  | _ => none

/-- Check the actual encoded CALL and its target for every caller site,
including the absence of unregistered CALL instructions. -/
def callSiteMatches (site : Site) : Bool :=
  let offset := offsets[site.val]!
  let instruction := instructionAt site
  match childAtOffset offset, instruction.op with
  | some child, .call (.rel displacement) =>
    BitVec.ofNat 64 offset + BitVec.ofNat 64 instruction.len + displacement == -childOffset child
  | none, .call _ => false
  | none, _ => true
  | some _, _ => false

theorem every_call_site_exact : ∀ site : Site, callSiteMatches site = true := by
  decide +kernel

end Discv5.HandleMessage.X86_64
