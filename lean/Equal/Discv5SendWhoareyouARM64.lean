import ImportedProofs.Discv5SendWhoareyouARM64.Consequences

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.AES128CTR.ARM64 Crypto.Baseline

theorem checked : Discv5.Baseline.Equal requirements := by
  constructor
  · intro s t copy ctr send calls challenge actual trace entry ran
    exact serial_reference entry ran
  · intro s t copy ctr send calls challenge actual trace entry ran
    obtain ⟨_, path⟩ := ran
    obtain ⟨final, log, mid, native, admitted, _, abi, _, facts⟩ := serial_execution entry
    obtain ⟨rfl, _, _⟩ := execution_unique admitted native path entry.prep.maskResumeOutside
    obtain ⟨_, _, _, _, _, _, frame⟩ := scheduled_whole entry native admitted facts (stationaryPeers _)
    exact ⟨abi, frame⟩
  · intro s t copy ctr send calls challenge actual trace entry ran
    exact ⟨(serial_effects entry ran).1, fun _ _ _ graph => graph.accesses⟩
  · intro s copy ctr send calls challenge actual entry
    obtain ⟨final, log, mid, native, admitted, _, _, bound, _⟩ := serial_execution entry
    refine ⟨final, log, ⟨mid, native⟩, bound, ?_⟩
    intro u other pathExists
    obtain ⟨_, path⟩ := pathExists
    obtain ⟨finalEq, traceEq, _⟩ := execution_unique admitted native path entry.prep.maskResumeOutside
    exact ⟨finalEq.symm, traceEq.symm⟩
  · intro s t copy ctr send calls challenge actual trace entry ran env
    obtain ⟨_, path⟩ := ran
    obtain ⟨final, log, mid, native, admitted, result, _, _, facts⟩ := serial_execution entry
    obtain ⟨rfl, rfl, _⟩ := execution_unique admitted native path entry.prep.maskResumeOutside
    obtain ⟨out, events, graph, cpu, cells, length, _⟩ := scheduled_whole entry native admitted facts env
    exact ⟨out, events, graph, length.symm, cpu, cells, scheduled_publication entry result cells,
      fun _ _ other length => graph.unique other length⟩
  · intro s t u v copy ctr send calls left right actual a b first second same r r'
    exact serial_public first second same r r'
  · intro s t copy ctr send calls challenge actual trace entry ran
    exact disclosure_of_result (serial_reference entry ran)
  · intro scalar copyCost queue s t u v copy ctr send calls left right actual a b first second same r r'
    exact congrArg (publicCost scalar copyCost queue) (serial_public first second same r r')
  · intro s t copy ctr send calls challenge actual trace entry ran
    exact serial_effects entry ran

end Discv5.SendWhoareyou.ARM64

namespace ARM64

theorem discv5_send_whoareyou.equal :
    Discv5.Baseline.Equal Discv5.SendWhoareyou.ARM64.requirements :=
  Discv5.SendWhoareyou.ARM64.checked

end ARM64
