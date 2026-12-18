import Models.Discv5OnHandshakeX86_64

namespace Discv5.OnHandshake.X86_64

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
    (loaded : ImageLoaded base s.mem) (here : s.rip = sitePC base i) :
    fetch base s = some (instructionAt i) := by
  have fits : i.val < offsets.length := i.isLt
  have bounded : ∀ off ∈ offsets, off < Image.x86_64.length := by decide +kernel
  rw [sitePC, getElem!_pos offsets i.val fits] at here
  have member : offsets[i.val] ∈ offsets := List.getElem_mem fits
  have offset : (s.rip - base).toNat = offsets[i.val] := by
    rw [here, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_trans (bounded _ member) (by decide))]
  have each := decode_at_site i
  unfold fetch
  rw [offset, if_pos member, loaded]
  simpa only [getElem!_pos offsets i.val fits] using each

open X86

inductive Child where
  | challenge_find | enr_decode | equal | node_find | id_verify | copy | derive_keys | message_decrypt | session_put | node_add | handle_message
  deriving DecidableEq

/-- Distances from the linked entry to each called symbol. -/
def childOffset : Child → Val
  | .challenge_find => 8640
  | .enr_decode => 14848
  | .equal => 15776
  | .node_find => 8080
  | .id_verify => 10768
  | .copy => 15808
  | .derive_keys => 11408
  | .message_decrypt => 12416
  | .session_put => 8848
  | .node_add => 7264
  | .handle_message => 3568

def childAtOffset : Nat → Option Child
  | 37 => some .challenge_find
  | 95 => some .enr_decode
  | 124 => some .equal
  | 159 => some .node_find
  | 203 => some .id_verify
  | 246 => some .copy
  | 264 => some .copy
  | 298 => some .derive_keys
  | 336 => some .message_decrypt
  | 370 => some .session_put
  | 405 => some .node_add
  | 413 => some .handle_message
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

end Discv5.OnHandshake.X86_64
