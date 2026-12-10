import Proofs.Discv5SetEndpointRISCV64CountedDispatch
import Proofs.Discv5SetEndpointRISCV64TraceUnique

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr view)
set_option maxRecDepth 4096

theorem exit_trace_length (s start : Machine) (base : Address) :
    (exitTrace s start base).length = 15 := by
  simp [exitTrace,restoreTrace]

theorem exit_trace_granted {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base) (sp : start.regs.get? .x2 = some (localStack s).base) :
    ∀ e ∈ exitTrace s start base, EventGranted p s base e := by
  intro e member
  simp only [exitTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with old | rfl | rfl
  · exact restore_trace_granted entry sp 13 (by decide) e old
  · exact caller_granted_register_site entry 76 rfl
  · exact caller_granted_register_site entry 77 rfl

theorem finish_status_count {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 62 s)
    (status : Address) (known : s.regs.get? .x22 = some status)
    (intact : SpillIntact p initial s) :
    ∃ t trace, Replay p base (link initial) s trace t ∧ trace.length = 16 ∧ (∀ e ∈ trace, EventGranted p initial base e) ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some status ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧ t.mem = s.mem := by
  obtain ⟨move,next⟩ := cursor.moveAt (j := (63 : SiteIndex)) entry .x10 .x22 status
    (by simpa [prepared,Gpr.read,read_put_other] using known) rfl rfl
  have pc : (writeAdvance base 62 s .x10 status (sitePC base 63)).regs.get? .PC = some (base + 174#64) := by
    simpa [sitePC,siteAt,sites] using next.pc
  have spill : SpillIntact p initial (writeAdvance base 62 s .x10 status (sitePC base 63)) :=
    spill_intact_memory intact rfl
  obtain ⟨t,tail,frame,returned,value,stack,saved,mem⟩ := exit_endpoint entry next.frame pc next.stack spill
  refine ⟨t,_,move.append tail,?_,?_,frame,returned,?_,stack,saved,mem⟩
  · simp [exit_trace_length]
  · intro e member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with rfl | old
    · exact caller_granted_register_site entry 62 rfl
    · exact exit_trace_granted entry next.stack e old
  exact value.trans (by simp [writeAdvance,prepared,Gpr.write,read_put_other,read_put])


theorem unsupported_returns_count {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (not4 : family p s ≠ 4#64) (not6 : family p s ≠ 6#64) :
    ∃ t trace, Replay p base (link s) s trace t ∧ trace.length = 38 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Frame p s t ∧
      t.regs.get? .PC = some (link s) ∧ t.regs.get? .x10 = some 0 ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      t.mem = (spillMemory p s 13).mem := by
  obtain ⟨trace,u,start,count,grants,c,r9,r18,r22,r5,present,memory⟩ := family_dispatch_count entry
  have c32 : Cursor p s base 32 u := by simpa [not4] using c
  obtain ⟨init,c33⟩ := c32.addAt (j := (33 : SiteIndex)) entry .x17 .zero 0 6 rfl rfl rfl
  obtain ⟨branch,c62⟩ := c33.notEqualAt (j := (62 : SiteIndex)) entry .x5 .x17 (family p s) 6 true 88
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r5)
    (by simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]) rfl (by simp [not6]) rfl
  have known : (jumpTo (writeAdvance base 32 u .x17 6 (sitePC base 33)) (sitePC base 62)).regs.get? .x22 = some 0 := by
    simpa [jumpTo,prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using r22
  have intact : SpillIntact p s (jumpTo (writeAdvance base 32 u .x17 6 (sitePC base 33)) (sitePC base 62)) :=
    spill_initial memory
  obtain ⟨t,tail,tailPath,tailCount,tailGrants,frame,pc,value,stack,saved,mem⟩ := finish_status_count entry c62 0 known intact
  refine ⟨t,_,(start.append init).append (branch.append tailPath),?_,?_,frame,pc,value,stack,saved,mem.trans memory⟩
  · simp [List.length_append,count,tailCount]
  · intro e member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with (old | rfl) | rfl | old
    · exact grants e old
    · exact caller_granted_register_site entry 32 rfl
    · exact caller_granted_register_site entry 33 rfl
    · exact tailGrants e old


theorem unsupported_completed_granted {p : Placement} {s t : Machine} {base : Address}
    {trace : List Event} (entry : Entry p s base)
    (not4 : family p s ≠ 4#64) (not6 : family p s ≠ 6#64)
    (done : Completed p base s t trace) :
    trace.length = 38 ∧ ∀ e ∈ trace, EventGranted p s base e := by
  obtain ⟨expected,expectedTrace,path,count,grants,frame,pc,value,stack,saved,mem⟩ :=
    unsupported_returns_count entry not4 not6
  have ⟨sameTrace,sameState⟩ := completed_trace_unique ⟨path,pc⟩ done
  rw [← sameTrace]
  exact ⟨count,grants⟩

theorem unsupported_partial_granted {p : Placement} {s u : Machine} {base : Address}
    {trace : List Event} (entry : Entry p s base)
    (not4 : family p s ≠ 4#64) (not6 : family p s ≠ 6#64)
    (part : Replay p base (link s) s trace u) :
    trace.length ≤ 38 ∧ ∀ e ∈ trace, EventGranted p s base e := by
  obtain ⟨expected,expectedTrace,path,count,grants,frame,pc,value,stack,saved,mem⟩ :=
    unsupported_returns_count entry not4 not6
  have ⟨partialGrants,bound⟩ := replay_prefix_granted ⟨path,pc⟩ grants part
  exact ⟨by omega,partialGrants⟩

theorem finish_after_second_count {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 61 s)
    (first second : Address) (left : s.regs.get? .x22 = some first)
    (right : s.regs.get? .x10 = some second) (intact : SpillIntact p initial s) :
    ∃ t trace, Replay p base (link initial) s trace t ∧ trace.length = 17 ∧ (∀ e ∈ trace, EventGranted p initial base e) ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some (first ||| second) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧ t.mem = s.mem := by
  obtain ⟨combine,next⟩ := cursor.orAt (j := (62 : SiteIndex)) entry .x22 .x22 .x10 first second
    (by simpa [prepared,Gpr.read,read_put_other] using left)
    (by simpa [prepared,Gpr.read,read_put_other] using right) rfl rfl
  have known : (writeAdvance base 61 s .x22 (first ||| second) (sitePC base 62)).regs.get? .x22 =
      some (first ||| second) := by simp [writeAdvance,prepared,Gpr.write,read_put_other,read_put]
  have spill : SpillIntact p initial (writeAdvance base 61 s .x22 (first ||| second) (sitePC base 62)) :=
    spill_intact_memory intact rfl
  obtain ⟨t,tail,tailPath,tailCount,tailGrants,frame,pc,value,stack,saved,mem⟩ := finish_status_count entry next _ known spill
  refine ⟨t,_,combine.append tailPath,?_,?_,frame,pc,value,stack,saved,mem⟩
  · simp [tailCount]
  · intro ev member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with rfl | old
    · exact caller_granted_register_site entry 61 rfl
    · exact tailGrants ev old


end Discv5.SetEndpoint.RISCV64
