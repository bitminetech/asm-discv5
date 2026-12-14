import ImportedProofs.Discv5ChallengeNew.RISCV64.FindHistory

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (Populated put_populated)
open Discv5.SetEndpoint.RISCV64 (decodeGPR assignGPR regNumber numberedReg
  assignGPR_run read_gpr_known load_byte_result load_word_result store_word_result)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

open Discv5.Reseed.RISCV64 (UserDecodeProfile)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SetEndpoint.RISCV64 (decodeGPR_put_pc)
open Discv5.NodeAdd.RISCV64 (retireScalar successful_scalar_retirement)
open Discv5.Reseed.RISCV64 (PeerWrite TranslatedMemory applyPeer applyHistory applyHistory_regs)

variable {p : Placement} {initial s t : Machine} {width : Nat} {base pc : Address} {op : instruction}
  {layout : TranslatedMemory} {ordinary : Address → Prop}

open Crypto.RISCV64.SailPort (stepScalar)
open Discv5.NodeFind.RISCV64.FindTrace (Precise)

inductive LookupStep (base : Address) (s t : Machine) : instruction → Discv5.NodeFind.RISCV64.Access → Prop where
  | caller (site : Site) (inside : site ∈ Discv5.NodeFind.RISCV64.sites)
      (position : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (native : stepScalar.run s = .ok (some site.instr) t) :
      LookupStep base s t site.instr (observed s (base + BitVec.ofNat 64 site.offset) site)
  | compare (site : Discv5.LoadBE.RISCV64.Site) (inside : site ∈ Discv5.Model.ByteEqual.RISCV64.sites)
      (position : s.regs.get? .PC = some (target base + BitVec.ofNat 64 site.offset))
      (native : stepScalar.run s = .ok (some site.instr) t) :
      LookupStep base s t site.instr (childAccess (Discv5.Model.ByteEqual.RISCV64.observe (target base) site s))

theorem find_caller_history {site : Site} (inside : site ∈ Discv5.NodeFind.RISCV64.sites)
    (ctx : FindContext layout ordinary p initial base) (state : FindState p initial s)
    (position : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (retired : (Discv5.NodeFind.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (precise : Precise p initial (observed s (base + BitVec.ofNat 64 site.offset) site))
    (past : List (Option (PeerWrite layout ordinary))) :
    FindState p initial t ∧ LookupStep base (applyHistory past s) (applyHistory past t)
      site.instr (observed s (base + BitVec.ofNat 64 site.offset) site) := by
  rw [find_scalar inside] at retired
  have shape := find_site_shape inside
  have grant := (state.operands (find_operand _ _ inside) precise).grant shape ctx.entry.alignment
  have one := FindRetired.mk ctx state position grant shape.supported retired
  have patched := one.history past
  have entry := patched.context.entry
  have frame := patched.state.frame
  have profile := find_profile entry patched.context.profile frame.stable
  obtain ⟨c, l⟩ := entry.platform.profile _ frame.stable
  have step := find_scalar_step_of_replay inside profile patched.position
    (actual_fetch entry frame inside patched.position) (Discv5.NodeFind.RISCV64.decoded _ c l inside)
    (by rw [find_scalar inside]; exact patched.ran)
  refine ⟨state.retired ctx.entry position grant shape.writable shape.supported retired, ?_⟩
  have out := LookupStep.caller site inside patched.position step
  simp only [observed, effectiveAddress, stackPointer, applyHistory_regs] at out ⊢
  exact out

theorem find_child_history {site : Discv5.LoadBE.RISCV64.Site}
    (inside : site ∈ Discv5.Model.ByteEqual.RISCV64.sites)
    (ctx : FindContext layout ordinary p initial base) (state : FindState p initial s)
    (position : s.regs.get? .PC = some (target base + BitVec.ofNat 64 site.offset))
    (retired : (Discv5.Model.ByteEqual.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (precise : Precise p initial (childAccess (Discv5.Model.ByteEqual.RISCV64.observe (target base) site s)))
    (past : List (Option (PeerWrite layout ordinary))) :
    FindState p initial t ∧ LookupStep base (applyHistory past s) (applyHistory past t) site.instr
      (childAccess (Discv5.Model.ByteEqual.RISCV64.observe (target base) site s)) := by
  rw [compare_scalar inside] at retired
  have shape := compare_site_shape inside
  have grant := (state.operands (compare_operand _ _ inside) precise).grant shape (find_child_base ctx.entry)
  have one := FindRetired.mk ctx state position grant shape.supported retired
  have patched := one.history past
  have entry := patched.context.entry
  have frame := patched.state.frame
  have profile := find_profile entry patched.context.profile frame.stable
  obtain ⟨c, l⟩ := entry.platform.profile _ frame.stable
  have step := comparator_scalar_step_of_replay inside profile patched.position
    (find_child_fetch entry frame inside patched.position)
    (Discv5.Model.ByteEqual.RISCV64.decoded_with_extensions _ c l inside)
    (by rw [compare_scalar inside]; exact patched.ran)
  refine ⟨state.retired ctx.entry position grant shape.writable shape.supported retired, ?_⟩
  have out := LookupStep.compare (base := base) site inside patched.position step
  simp only [Discv5.Model.ByteEqual.RISCV64.observe, Discv5.Model.ByteEqual.RISCV64.left,
    Discv5.Model.ByteEqual.RISCV64.right, applyHistory_regs] at out ⊢
  exact out

end Discv5.ChallengeNew.RISCV64
