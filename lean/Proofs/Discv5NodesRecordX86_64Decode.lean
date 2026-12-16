import Models.Discv5NodesRecordX86_64

namespace Discv5.NodesRecord.X86_64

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
  | copy | decode | endpoint | distance | equal | find | emit | insert | addNode
  deriving DecidableEq

def childOffset : Child → Val
  | .copy => 13968
  | .decode => 13008
  | .endpoint => 7264
  | .distance => 13888
  | .equal => 13936
  | .find => 2864
  | .emit => 3776
  | .insert => 2704
  | .addNode => 5424

def childAtOffset : Nat → Option Child
  | 137 => some .copy
  | 166 => some .decode
  | 194 => some .endpoint
  | 235 => some .distance
  | 301 => some .equal
  | 333 => some .copy
  | 354 => some .copy
  | 370 => some .find
  | 383 => some .emit
  | 402 => some .insert
  | 424 => some .addNode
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

end Discv5.NodesRecord.X86_64
