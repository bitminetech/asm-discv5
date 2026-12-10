import Requirements.Discv5SessionPutX86_64Policy
import Proofs.Discv5SessionPutX86_64CallerRegions
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000

theorem expected_stage {a : Discv5.SessionFind.X86_64.Authority}
    {g h : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : Discv5.SessionPut.ExpectedX86_64.StagePolicy a g h stop s) : StagePolicy a g h stop s := by
  exact ⟨p.live, p.loaded, p.pushApart, ⟨p.code.away, p.code.executable⟩,
    p.findCanonical, p.findEntry, p.findStop, p.codeApart, p.ctx, p.id, p.endpoint,
    p.slots, p.tableNonzero, p.tableValid, p.copyCanonical, p.firstEntry, p.secondEntry,
    p.copyOutside, p.parentFirstOutside, p.parentSecondOutside, p.parentCallApart,
    p.copyFirstOutside, p.copyStackOutside, p.copyCallApart⟩

theorem expected_termination {a : Discv5.SessionFind.X86_64.Authority}
    {g h : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : Discv5.SessionPut.ExpectedX86_64.TerminationPolicy a g h stop s) : TerminationPolicy a g h stop s := by
  exact ⟨expected_stage p.stage, p.tailCode, p.tailStack, p.stackLoan, p.stackCall,
    p.stackFirst, p.stackSecond, p.returnCanonical, p.returnStop⟩

theorem expected_regions {s : Cpu} (p : Discv5.SessionPut.ExpectedX86_64.CallerRegions s) : CallerRegions s := by
  exact ⟨p.stackOutput, p.idStack, p.endpointStack, p.endpointSlot, p.clockStack,
    p.clockSlot, p.keyStack, p.keySlot⟩
end Discv5.SessionPut.X86_64
