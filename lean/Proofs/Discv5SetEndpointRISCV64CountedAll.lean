import Proofs.Discv5SetEndpointRISCV64CountedIPv6

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

/-- Every completed native wrapper trace has the same checked finite bound
and grants, including both actual linked table updates and the byte store. -/
theorem completed_count_and_grants {p : Placement} {s t : Machine} {base : Address}
    {trace : List Event} (entry : Entry p s base) (done : Completed p base s t trace) :
    trace.length ≤ 29089 ∧ ∀ e ∈ trace, EventGranted p s base e := by
  by_cases family4 : family p s = 4#64
  · by_cases zero : port p s = 0#64
    · obtain ⟨bound,grants⟩ := ipv4_zero_completed_granted entry family4 zero done
      exact ⟨by omega,grants⟩
    · obtain ⟨first,old,storeInput,second,mid,expected,events,path,bound,grants,frame,pc,rest⟩ :=
        ipv4_nonzero_returns_count entry family4 zero
      have ⟨sameTrace,sameState⟩ := completed_trace_unique ⟨path,pc⟩ done
      rw [← sameTrace]
      exact ⟨by omega,grants⟩
  · by_cases family6 : family p s = 6#64
    · by_cases zero : port p s = 0#64
      · obtain ⟨bound,grants⟩ := ipv6_zero_completed_granted entry family6 zero done
        exact ⟨by omega,grants⟩
      · obtain ⟨first,old,storeInput,second,mid,expected,events,path,bound,grants,frame,pc,rest⟩ :=
          ipv6_nonzero_returns_count entry family6 zero
        have ⟨sameTrace,sameState⟩ := completed_trace_unique ⟨path,pc⟩ done
        rw [← sameTrace]
        exact ⟨by omega,grants⟩
    · obtain ⟨count,grants⟩ := unsupported_completed_granted entry family4 family6 done
      exact ⟨by omega,grants⟩

theorem native_execution_bounded {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    ∃ n t, n ≤ 29089 ∧ NativeRun (link s) s n t ∧ t.regs.get? .PC = some (link s) ∧
      (∀ m u, NativeRun (link s) s m u → m ≤ n) := by
  obtain ⟨t,trace,done,rest⟩ := reference_execution entry
  have bound := (completed_count_and_grants entry done).1
  have run := done.1.guarded entry
  exact ⟨trace.length,t,bound,run,done.2,fun _ _ part => run.prefix_bound part done.2⟩

end Discv5.SetEndpoint.RISCV64
