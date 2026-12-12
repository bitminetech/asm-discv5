import ImportedProofs.Discv5ChallengeNew.X86_64.WrapperStep
import ImportedProofs.Discv5ChallengeNew.X86_64.FindCall
import ImportedProofs.Discv5ChallengeNew.X86_64.RandomCall
import ImportedProofs.Discv5ChallengeNew.X86_64.StoreCall

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)

inductive Child
  | copy (site : CopySite)
  | draw (site : DrawSite)
  | find
  | store

def Child.offset : Child → Nat
  | .copy .sender => 43
  | .copy .endpoint => 61
  | .draw .iv => 89
  | .copy .protocol => 110
  | .copy .nonce => 139
  | .draw .idNonce => 166
  | .find => 178
  | .store => 204

def Child.code (kind : Child) (s : Cpu) : Region :=
  match kind with
  | .copy _ => copyCode s
  | .draw _ => randomCode s
  | .find => findCode s
  | .store => storeCode s

theorem Child.code_member (kind : Child) (s : Cpu) (sha : Val) :
    kind.code s ∈ codeRegions s sha := by
  cases kind <;> simp [Child.code, codeRegions, copyCode, randomCode, findCode, storeCode]

theorem Child.available (kind : Child) (s : Cpu) : 0 < (kind.code s).bytes := by
  cases kind <;> simp [Child.code, copyCode, randomCode, Random.X86_64.program,
    Random.X86_64.extent, findCode, storeCode, Copy.Image.x86_64, NodeFind.Image.x86_64]

theorem Child.resolve (kind : Child) (s : Cpu) :
    ∃ rel, kind.offset ∈ offsets ∧ kind.offset + 5 ≤ extent ∧ kind.offset < extent ∧
      fetchAt kind.offset = some ⟨.call (.rel rel), 5⟩ ∧
      s.rip + BitVec.ofNat 64 kind.offset + 5#64 + rel = (kind.code s).base := by
  have listed : kind.offset ∈ [43, 61, 89, 110, 139, 166, 178, 204] := by
    cases kind with
    | copy site => cases site <;> decide
    | draw site => cases site <;> decide
    | find | store => decide
  obtain ⟨rel, address, member, fits, instruction, linked, chosen⟩ := callTarget s.rip kind.offset listed
  refine ⟨rel, member, fits, by omega, instruction, linked.trans (chosen.trans ?_)⟩
  cases kind with
  | copy site => cases site <;> rfl
  | draw site => cases site <;> rfl
  | find | store => rfl

def Child.events (kind : Child) (s : Cpu) : List Event :=
  (fetchAt kind.offset).toList.map fun op =>
    (s.rip + BitVec.ofNat 64 kind.offset, op, [⟨true, (callSlot s).base, 8⟩])

theorem Child.enter {s v : Cpu} {sha d a} (entry : Entry s sha d a) (kind : Child)
    (phase : WrapperPlacement (s := s) sha v kind.offset)
    (stack : v.regs.rsp = s.regs.rsp - 56#64) :
    let child := enterChild v (kind.code s).base
    WrapperReplay s.rip (continuation s) v (kind.events s) child ∧
      Random.X86_64.Audited (scope s sha) (kind.events s) ∧ Frame s child.mem ∧
      child.regs.rsp = (callSlot s).base ∧
      child.mem.readSize .q child.regs.rsp = s.rip + BitVec.ofNat 64 (kind.offset + 5) := by
  obtain ⟨rel, listed, fits, site, decoded, linked⟩ := kind.resolve s
  let i : Instr := ⟨.call (.rel rel),5⟩
  have targetValid := entry.codeValid _ (kind.code_member s sha)
  have targetRegion := caller_region_contains_offset _ targetValid 0 (kind.available s)
  have targetCanonical : canonical (kind.code s).base = true :=
    entry.canonicalBytes _ (.inl (shared_code (kind.code_member s sha) (by simpa using targetRegion)))
  have sp : v.regs.rsp - 8#64 = (callSlot s).base := by
    rw [stack]
    unfold callSlot
    dsimp only
    bv_omega
  have observed : Random.X86_64.accesses i v =
      some [⟨true, (callSlot s).base, 8⟩] := by
    change some ([⟨true, v.regs.rsp - 8#64, 8⟩] : List DataAccess) = _
    rw [sp]
  have allowed : Random.X86_64.Supported i := .inl (.call ⟨rel, rfl⟩)
  have executed := (retireCall (s := v) listed fits phase.pc phase.live
    (phase.frame.wrapperLoaded entry) targetCanonical decoded linked).2
  have localStep := wrapper_step entry phase listed fits site decoded allowed observed ?_ ?_
  · rw [executed] at localStep
    have exactEvents : kind.events s = [(v.rip, i, [⟨true, (callSlot s).base, 8⟩])] := by
      simp [Child.events, decoded, phase.pc, i]
    refine ⟨exactEvents ▸ localStep.1, exactEvents ▸ localStep.2.1, localStep.2.2, sp, ?_⟩
    change (v.mem.writeSize .q (v.regs.rsp - 8#64) (v.rip + 5#64)).readSize .q
      (v.regs.rsp - 8#64) = _
    rw [read64_write64, phase.pc, BitVec.add_assoc, BitVec.ofNat_add]
  · rintro p ⟨access, member, read, _⟩
    have eq := List.mem_singleton.mp member
    subst access
    cases read
  · intro p write
    exact single_write_grant (s := s) (r := callSlot s) (call_slot_valid entry)
      (fun q inside => ⟨stackBytes s, by simp, call_slot_within entry inside⟩) write

def Child.Arguments (kind : Child) (s v : Cpu) : Prop :=
  match kind with
  | .copy site => v.regs.rsi = (site.source s).base ∧
      v.regs.rdi = (site.destination s).base ∧ v.regs.rdx.toNat = (site.source s).bytes
  | .draw site => v.regs.rdi = root s ∧
      v.regs.rsi = (site.destination s).base ∧ v.regs.rdx.toNat = 16
  | .find => v.regs.rdi = scratch s ∧ v.regs.rsi = senderAddress s
  | .store => v.regs.rdi = (sequenceBytes s).base ∧ v.regs.rdx.toNat = 8

def Child.Call (kind : Child) (s u : Cpu) : Prop :=
  match kind with
  | .copy site => CopyCall site s u
  | .draw site => RandomCall site s u
  | .find => FindCall s u
  | .store => StoreCall s u

theorem Child.boundary (kind : Child) {s v : Cpu} {sha d a}
    (entry : Entry s sha d a) (phase : WrapperPlacement (s := s) sha v kind.offset)
    (stack : v.regs.rsp = s.regs.rsp - 56#64) (args : kind.Arguments s v) :
    let u := enterChild v (kind.code s).base
    WrapperReplay s.rip (continuation s) v (kind.events s) u ∧
      Random.X86_64.Audited (scope s sha) (kind.events s) ∧ kind.Call s u := by
  obtain ⟨retired, grant, frame, entered, returnWord⟩ := kind.enter entry phase stack
  refine ⟨retired, grant, ?_⟩
  cases kind with
  | copy site =>
    obtain ⟨sender, destination, length⟩ := args
    exact ⟨frame, rfl, entered, phase.live, phase.forward, sender, destination, length,
      returnWord.trans (by cases site <;> rfl)⟩
  | draw site =>
    obtain ⟨state, destination, length⟩ := args
    exact ⟨frame, rfl, entered, phase.live, phase.forward, state, destination, length,
      returnWord.trans (by cases site <;> rfl)⟩
  | find =>
    exact ⟨frame, rfl, entered, phase.live, phase.forward, args.1, args.2, returnWord⟩
  | store =>
    exact ⟨frame, rfl, entered, phase.live, args.1, args.2, returnWord⟩

end Discv5.ChallengeNew.X86_64
