import Proofs.Discv5IPFitsX86_64Step

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect read_write_word)

set_option maxRecDepth 4000

inductive CallSite
  | candidateLAN | subnetPrefix | slotLAN

def CallSite.site : CallSite → Site
  | .candidateLAN => 19
  | .subnetPrefix => 42
  | .slotLAN => 49

def CallSite.resume : CallSite → Site
  | .candidateLAN => 20
  | .subnetPrefix => 43
  | .slotLAN => 50

def CallSite.delta : CallSite → Val
  | .candidateLAN => -345
  | .subnetPrefix => -263
  | .slotLAN => -484

def CallSite.destination (site : CallSite) (base : Val) : Val :=
  match site with
  | .candidateLAN | .slotLAN => lanTarget base
  | .subnetPrefix => prefixTarget base

def CallSite.region (site : CallSite) (initial : Cpu) : Region :=
  match site with
  | .candidateLAN | .slotLAN => lanCode initial
  | .subnetPrefix => prefixCode initial

def entered (initial s : Cpu) (site : CallSite) : Cpu :=
  (s.push .q (sitePC initial.rip site.resume)).setRip (site.destination initial.rip)

theorem entry_stack {initial s : Cpu} {site : CallSite} (cursor : Cursor initial site.site s) :
    (entered initial s site).regs.rsp = (stack initial).base := by
  change s.regs.rsp - 8#64 = initial.regs.rsp - 96#64
  rw [cursor.sp, BitVec.sub_sub]
  rfl

theorem entry_memory {initial s : Cpu} {site : CallSite} (cursor : Cursor initial site.site s) :
    (entered initial s site).mem = s.mem.writeSize .q (stack initial).base (sitePC initial.rip site.resume) := by
  have ptr := entry_stack cursor
  change s.regs.rsp - 8#64 = (stack initial).base at ptr
  change s.mem.writeSize .q (s.regs.rsp - 8#64) _ = _
  rw [ptr]

theorem entry_return {initial s : Cpu} {site : CallSite} (cursor : Cursor initial site.site s) :
    returnPC (entered initial s site) = sitePC initial.rip site.resume := by
  unfold returnPC
  rw [entry_stack cursor, entry_memory cursor, read_write_word]

theorem entry_read_frame {g : Grants} {initial s : Cpu} {site : CallSite}
    (entry : Entry g initial) (cursor : Cursor initial site.site s) : stableBytes initial (entered initial s site) := by
  intro a outside
  rw [entry_memory cursor, Mem.writeSize, writeN_outside]
  · exact cursor.memory a outside
  · intro k hi eq
    change k < 8 at hi
    exact outside (eq ▸ offset_in (frame_valid entry) (show k < (stack initial).size by change k < 96; omega))

theorem returned_cursor {g : Grants} {initial s final : Cpu} {site : CallSite}
    (entry : Entry g initial) (cursor : Cursor initial site.site s)
    (mem : final.mem = (entered initial s site).mem)
    (live : final.ms = none) (pc : final.rip = returnPC (entered initial s site))
    (sp : final.regs.rsp = (entered initial s site).regs.rsp + 8#64) :
    Cursor initial site.resume final := by
  have rip := pc.trans (entry_return cursor)
  have stackPointer : final.regs.rsp = initial.regs.rsp - 88#64 := by
    rw [sp, entry_stack cursor]
    change initial.regs.rsp - 96#64 + 8#64 = _
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stable : stableBytes initial final := by
    intro a outside
    rw [mem]
    exact entry_read_frame entry cursor a outside
  refine ⟨rip, live, stackPointer, stable, ?_⟩
  intro a outside
  rw [mem, entry_memory cursor, Mem.writeSize, writeN_outside]
  · exact cursor.saved a outside
  · intro k hi eq
    change k < 8 at hi
    have valid : (workArea initial).Valid := by
      have granted := frame_valid entry
      change (stack initial).base.toNat + 96 ≤ 2^64 at granted
      change (stack initial).base.toNat + 48 ≤ 2^64
      omega
    exact outside (eq ▸ offset_in valid (show k < (workArea initial).size by change k < 48; omega))

theorem entry_call {g : Grants} {initial s : Cpu} (entry : Entry g initial) (site : CallSite)
    (cursor : Cursor initial site.site s) :
    Replay initial.rip (returnPC initial) s
      [⟨sitePC initial.rip site.site, 5, none, some ((stack initial).base, 8)⟩] (entered initial s site) := by
  have binding : s.rip + 5#64 + site.delta = site.destination initial.rip := by
    rw [cursor.here]
    obtain ⟨a, b, c⟩ := call_binding initial.rip
    cases site
    · exact a
    · exact b
    · exact c
  have destination : canonical (site.destination initial.rip) = true := by
    have listed : site.region initial ∈ codeLoans initial := by cases site <;> simp [CallSite.region, codeLoans]
    have start : (site.region initial).Contains (site.destination initial.rip) := by
      have member := show ∀ r : Region, 0 < r.size → r.Contains r.base from
        fun r nonempty => ⟨Nat.le_refl _, Nat.lt_add_of_pos_right nonempty⟩
      cases site
      · exact member (lanCode initial) (by change 0 < 180; decide)
      · exact member (prefixCode initial) (by change 0 < 70; decide)
      · exact member (lanCode initial) (by change 0 < 180; decide)
    exact (entry.executable _ listed _ start).1
  have target : canonical (s.rip + 5#64 + site.delta) = true := binding.symm ▸ destination
  have opcode : instructionAt site.site = ⟨.call (.rel site.delta), 5⟩ := by cases site <;> rfl
  have resume : s.rip + 5#64 = sitePC initial.rip site.resume := by
    rw [cursor.here]
    exact next_pc _ _ _ 5 (by cases site <;> rfl)
  have effect : step (instructionAt site.site) s = entered initial s site := by
    rw [opcode, call_effect _ _ cursor.live target, binding, resume]
    rfl
  have observed := cursor.retireAt entry effect
  rw [opcode] at observed
  change Replay initial.rip (returnPC initial) s
    [⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩] (entered initial s site) at observed
  have ptr := entry_stack cursor
  change s.regs.rsp - 8#64 = (stack initial).base at ptr
  rwa [cursor.here, ptr] at observed

end Discv5.IPFits.X86_64
