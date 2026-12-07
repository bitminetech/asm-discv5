import Models.Discv5IPFitsARM64

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline

theorem decoded_image : Image.arm64.map decode = instructions.map some := by
  decide +kernel

theorem fetch_image {base : Address} {mem : Memory} (image : ImageLoaded base mem) (i : Site) :
    (program base).fetchMem mem (sitePC base i) = some instructions[i.val]! := by
  have decoded : ∀ j : Site, decode Image.arm64[j.val]! = some instructions[j.val]! := by
    decide +kernel
  obtain ⟨aligned, executable, word⟩ := image i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoded i

theorem Replay.append {base stop : Address} {s t u : State} {head tail : List Access}
    (a : Replay base stop s head t) (b : Replay base stop t tail u) :
    Replay base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next running inside opcode allowed _ ih => exact .next running inside opcode allowed (ih b)

theorem Replay.native {base stop : Address} {s t : State} {events : List Access}
    (run : Replay base stop s events t) : StepsUntil (program base) (fun st => st.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next running inside opcode _ _ ih => exact .step inside (.exec running opcode) ih

theorem Replay.erase {base stop : Address} {s t : State} {events : List Access}
    (run : Replay base stop s events t) : NativeReplay base stop s events t := by
  induction run with
  | done => exact .done _
  | next running inside opcode _ _ ih => exact .next running inside opcode ih

theorem caller_member (i : Site) : LinkedInstruction instructions[i.val]! := by
  refine Or.inl ?_
  have inside : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val inside]
  exact List.getElem_mem inside

theorem prefix_member (i : Fin 20) :
    LinkedInstruction Discv5.Model.PrefixEqual.ARM64.instructions[i.val]! := by
  refine Or.inr (Or.inr ?_)
  have inside : i.val < Discv5.Model.PrefixEqual.ARM64.instructions.length := i.isLt
  rw [getElem!_pos Discv5.Model.PrefixEqual.ARM64.instructions i.val inside]
  exact List.getElem_mem inside

inductive CallSite where
  | candidateLAN
  | subnetPrefix
  | slotLAN

def CallSite.site : CallSite → Site
  | .candidateLAN => 19
  | .subnetPrefix => 41
  | .slotLAN => 46

def CallSite.delta : CallSite → Address
  | .candidateLAN => -380
  | .subnetPrefix => -244
  | .slotLAN => -488

def CallSite.target (base : Address) : CallSite → Address
  | .candidateLAN => lanTarget base
  | .subnetPrefix => prefixTarget base
  | .slotLAN => lanTarget base

theorem call_opcode (call : CallSite) : instructions[call.site.val]! = .bl call.delta := by
  cases call <;> rfl

theorem call_target (base : Address) (call : CallSite) :
    sitePC base call.site + call.delta = call.target base := by
  cases call <;>
    simp only [sitePC, CallSite.site, CallSite.delta, CallSite.target, lanTarget, prefixTarget,
      BitVec.add_assoc, BitVec.sub_eq_add_neg] <;> rfl

end Discv5.IPFits.ARM64
