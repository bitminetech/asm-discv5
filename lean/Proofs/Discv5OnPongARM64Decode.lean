import Models.Discv5OnPongARM64

namespace Discv5.OnPong.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem decode_image : Image.arm64.map decode = instructions.map some := by
  decide +kernel

theorem fetch_image {base : Address} {m : Memory} (loaded : ImageLoaded base m) (i : Site) :
    (program base).fetchMem m (sitePC base i) = some instructions[i.val]! := by
  have decoded : ∀ j : Site, decode Image.arm64[j.val]! = some instructions[j.val]! := by decide +kernel
  obtain ⟨aligned, executable, word⟩ := loaded i
  simpa only [Program.fetchMem,aligned,if_pos,executable,word] using decoded i

def callSites : List (Site × Child × Address) :=
  [(12,.msg_field,-1008), (15,.item_uint,-940), (20,.load_be,-13632), (25,.request_match,-6244), (30,.msg_field,-1080), (43,.msg_field,-1132), (46,.item_uint,-1064), (54,.action,-7608), (69,.copy,-14036), (73,.copy,-14052), (77,.request_end,-2804), (80,.node_find,-6176), (91,.request_start,-3148)]

theorem calls_complete (i : Site) :
    childAt i = (callSites.find? (fun binding => binding.1 == i)).map (fun binding => binding.2.1) := by
  exact (show ∀ i : Site, childAt i = (callSites.find? (fun binding => binding.1 == i)).map (fun binding => binding.2.1)
    from by decide +kernel) i

def linkedCall (i : Site) : Bool :=
  match instructions[i.val]! with
  | .bl delta => callSites.any (fun binding => binding.1 == i && binding.2.2 == delta)
  | _ => (childAt i).isNone

theorem every_call_linked (i : Site) : linkedCall i = true :=
  (show ∀ i : Site, linkedCall i = true from by decide +kernel) i

theorem call_destination (base : Address) {i : Site} {callee : Child} {delta : Address}
    (site : (i,callee,delta) ∈ callSites) :
    instructions[i.val]! = .bl delta ∧ childAt i = some callee ∧ sitePC base i+delta = childPC base callee := by
  have audit : ∀ binding ∈ callSites,
      instructions[binding.1.val]! = .bl binding.2.2 ∧ childAt binding.1 = some binding.2.1 ∧
        BitVec.ofNat 64 (4*binding.1.val)+binding.2.2 = -childOffset binding.2.1 := by
    decide +kernel
  obtain ⟨opcode,marked,target⟩ := audit (i,callee,delta) site
  refine ⟨opcode,marked,?_⟩
  rw [sitePC,childPC,BitVec.sub_eq_add_neg,BitVec.add_assoc,target]

end Discv5.OnPong.ARM64
