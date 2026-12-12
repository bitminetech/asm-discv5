import Proofs.Discv5NodeAddX86_64StackControl

namespace Discv5.NodeAdd.X86_64
open X86
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

structure FrameLink where
  offset : Val
  slotDepth : Nat
  deriving DecidableEq

structure FrameLocation where
  offset : Val
  depth : Nat
  links : List FrameLink
  deriving DecidableEq

inductive FrameOp where
  | steady
  | push (src : GPR)
  | pop (dst : GPR)
  | allocate (n : Nat)
  | release (n : Nat)
  | call (off : Val)
  | ret
  deriving DecidableEq

def frameOp (i : Instr) : Option FrameOp :=
  match i.op with
  | .push .q (.reg src false) => some (.push src)
  | .pop .q (.reg r false) => if r = .rsp then none else some (.pop r)
  | .bin .sub .q (.reg .rsp false) (.imm n) => some (.allocate n.toNat)
  | .bin .add .q (.reg .rsp false) (.imm n) => some (.release n.toNat)
  | .call (.rel off) => some (.call off)
  | .ret => some .ret
  | _ => if neutralStack i then some .steady else none

structure FrameSite where
  pc : FrameLocation
  instruction : Instr
  deriving DecidableEq

private def routineSites (offset : Val) (depth : Nat → Nat) (links : List FrameLink)
    (offsets : List Nat) (instructions : List Instr) : List FrameSite :=
  ((offsets.zip instructions).zipIdx).map fun ((ip, instr), j) =>
    ⟨⟨offset + BitVec.ofNat 64 ip, depth j, links⟩, instr⟩

private def outerDepth (i : Nat) : Nat :=
  if i ≤ 6 then 8*i else if i ≤ 109 then 88 else 48-8*(i-110)

private def childDepth (release localSize i : Nat) : Nat :=
  if i ≤ 6 then 96+8*i else if i ≤ release then 144+localSize else 144-8*(i-(release+1))

def wrapperStackSites : List FrameSite := routineSites 0 outerDepth [] offsets instructions

private def entryLink (offset : Val) : FrameLink := ⟨offset,96⟩

def endpointStackSites : List FrameSite :=
  routineSites (-1840#64) (fun _ => 96) [entryLink 34]
    Discv5.ENREndpoint.X86_64.offsets Discv5.ENREndpoint.X86_64.instructions

def sameIdStackSites : List FrameSite :=
  routineSites (-8512#64) (fun _ => 96) [entryLink 64]
    Discv5.Model.ByteEqual.X86_64.offsets Discv5.Model.ByteEqual.X86_64.instructions

def findStackSites : List FrameSite :=
  routineSites (-816#64) (childDepth 26 8) [entryLink 89]
    Discv5.NodeFind.X86_64.offsets Discv5.NodeFind.X86_64.instructions

def findEqualStackSites : List FrameSite :=
  routineSites (-8512#64) (fun _ => 160) [⟨-816#64 + 61#64,160⟩,entryLink 89]
    Discv5.Model.ByteEqual.X86_64.offsets Discv5.Model.ByteEqual.X86_64.instructions

def fitsStackSites : List FrameSite :=
  [132#64,183#64].flatMap fun link =>
    routineSites (-320#64) (childDepth 73 40) [entryLink link]
      Discv5.IPFits.X86_64.offsets Discv5.IPFits.X86_64.instructions

def lanStackSites : List FrameSite :=
  [132#64,183#64].flatMap fun link =>
    [73#64,212#64].flatMap fun resume =>
      routineSites (-592#64) (fun _ => 192) [⟨-320#64 + resume,192⟩,entryLink link]
        Discv5.IPLAN.X86_64.offsets Discv5.IPLAN.X86_64.instructions

def prefixStackSites : List FrameSite :=
  [132#64,183#64].flatMap fun link =>
    routineSites (-400#64) (fun _ => 192) [⟨-320#64 + 183#64,192⟩,entryLink link]
      Discv5.Model.PrefixEqual.X86_64.offsets Discv5.Model.PrefixEqual.X86_64.instructions

def bucketStackSites : List FrameSite :=
  routineSites (-880#64) (childDepth 12 8) [entryLink 164]
    Discv5.Bucket.X86_64.offsets Discv5.Bucket.X86_64.instructions

def distanceStackSites : List FrameSite :=
  routineSites (-8464#64) (fun _ => 160) [⟨-880#64 + 23#64,160⟩,entryLink 164]
    Discv5.LogDistance.X86_64.offsets Discv5.LogDistance.X86_64.instructions

def countStackSites : List FrameSite :=
  [208#64,241#64].flatMap fun link =>
    routineSites (-704#64) (fun _ => 96) [entryLink link]
      Discv5.Model.NodeCount.X86_64.offsets Discv5.Model.NodeCount.X86_64.instructions

def zeroStackSites : List FrameSite :=
  routineSites (-8528#64) (fun _ => 96) [entryLink 283]
    Discv5.Zero.X86_64.offsets Discv5.Zero.X86_64.instructions

def copyStackSites : List FrameSite :=
  [353#64,372#64,390#64,431#64].flatMap fun link =>
    routineSites (-8544#64) (fun _ => 96) [entryLink link]
      Discv5.Copy.X86_64.offsets Discv5.Copy.X86_64.instructions

def stackSites : List FrameSite :=
  wrapperStackSites ++ endpointStackSites ++ sameIdStackSites ++ findStackSites ++ findEqualStackSites ++
  fitsStackSites ++ lanStackSites ++ prefixStackSites ++ bucketStackSites ++ distanceStackSites ++
  countStackSites ++ zeroStackSites ++ copyStackSites

/-- The statically checked locations at all successors, including a return to the
outer caller. Return targets in the graph come from the real call instruction. -/
def successors (site : FrameSite) : Option (List FrameLocation) :=
  let c := site.pc
  let next := c.offset + BitVec.ofNat 64 site.instruction.len
  match frameOp site.instruction with
  | some .steady => some ((neutralSuccessors c.offset site.instruction).map fun pc => {c with offset := pc})
  | some (.push _) => some [⟨next,c.depth+8,c.links⟩]
  | some (.pop _) => if c.depth < 8 then none else some [⟨next,c.depth-8,c.links⟩]
  | some (.allocate n) => some [⟨next,c.depth+n,c.links⟩]
  | some (.release n) => if c.depth < n then none else some [⟨next,c.depth-n,c.links⟩]
  | some (.call off) => some [⟨next+off,c.depth+8,⟨next,c.depth+8⟩::c.links⟩]
  | some .ret =>
    match c.links with
    | l :: ls => if c.depth = l.slotDepth ∧ 8 ≤ c.depth then some [⟨l.offset,c.depth-8,ls⟩] else none
    | [] => if c.depth = 0 then some [] else none
  | none => none

def locations : List FrameLocation := stackSites.map FrameSite.pc

def frameSiteClosed (site : FrameSite) : Bool :=
  decide (site.pc.depth ≤ 192) && ((successors site).isSome) &&
    ((successors site).getD []).all (fun target => decide (target ∈ locations))

private theorem all_of_take_drop {α : Type} {xs : List α} {p : α → Bool} (n : Nat)
    (first : (xs.take n).all p = true) (rest : (xs.drop n).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, first, rest]
  rfl

-- Bound the kernel's per-certificate reduction cache by checking one slice at a time.
-- Each slice still checks every successor against the full location graph.
private theorem checkSites0 : (stackSites.take 64).all frameSiteClosed = true := by
  decide +kernel

private theorem checkSites64 : ((stackSites.drop 64).take 64).all frameSiteClosed = true := by
  decide +kernel

private theorem checkSites128 : ((stackSites.drop 128).take 64).all frameSiteClosed = true := by
  decide +kernel

private theorem checkSites192 : ((stackSites.drop 192).take 64).all frameSiteClosed = true := by
  decide +kernel

private theorem checkSites256 : ((stackSites.drop 256).take 64).all frameSiteClosed = true := by
  decide +kernel

private theorem checkSites320 : ((stackSites.drop 320).take 64).all frameSiteClosed = true := by
  decide +kernel

private theorem checkSites384 : ((stackSites.drop 384).take 64).all frameSiteClosed = true := by
  decide +kernel

private theorem checkSites448 : ((stackSites.drop 448).take 64).all frameSiteClosed = true := by
  decide +kernel

private theorem checkSites512 : ((stackSites.drop 512).take 64).all frameSiteClosed = true := by
  decide +kernel

private theorem checkSites576 : ((stackSites.drop 576).take 64).all frameSiteClosed = true := by
  decide +kernel

private theorem checkSites640 : ((stackSites.drop 640).take 64).all frameSiteClosed = true := by
  decide +kernel

private theorem checkSites704 : (stackSites.drop 704).all frameSiteClosed = true := by
  decide +kernel

theorem stack_graph_closed : ∀ site ∈ stackSites, frameSiteClosed site = true := by
  apply List.all_eq_true.mp
  apply all_of_take_drop 64 checkSites0
  apply all_of_take_drop 64 checkSites64
  simp only [List.drop_drop, Nat.reduceAdd]
  apply all_of_take_drop 64 checkSites128
  simp only [List.drop_drop, Nat.reduceAdd]
  apply all_of_take_drop 64 checkSites192
  simp only [List.drop_drop, Nat.reduceAdd]
  apply all_of_take_drop 64 checkSites256
  simp only [List.drop_drop, Nat.reduceAdd]
  apply all_of_take_drop 64 checkSites320
  simp only [List.drop_drop, Nat.reduceAdd]
  apply all_of_take_drop 64 checkSites384
  simp only [List.drop_drop, Nat.reduceAdd]
  apply all_of_take_drop 64 checkSites448
  simp only [List.drop_drop, Nat.reduceAdd]
  apply all_of_take_drop 64 checkSites512
  simp only [List.drop_drop, Nat.reduceAdd]
  apply all_of_take_drop 64 checkSites576
  simp only [List.drop_drop, Nat.reduceAdd]
  apply all_of_take_drop 64 checkSites640
  simp only [List.drop_drop, Nat.reduceAdd]
  exact checkSites704

theorem frame_graph_start : (⟨⟨0,0,[]⟩, instructionAt ⟨0, by decide⟩⟩ : FrameSite) ∈ stackSites := by
  decide +kernel

theorem frame_graph_depth {site : FrameSite} (member : site ∈ stackSites) : site.pc.depth ≤ 192 := by
  have checked := stack_graph_closed site member
  simp only [frameSiteClosed, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact checked.1.1

theorem frame_graph_successor {site : FrameSite} {next : FrameLocation} (member : site ∈ stackSites)
    (successor : next ∈ (successors site).getD []) :
    ∃ newSite ∈ stackSites, newSite.pc = next := by
  have checked := stack_graph_closed site member
  simp only [frameSiteClosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  exact List.mem_map.mp (checked.2 _ successor)

theorem frame_graph_next {site : FrameSite} (member : site ∈ stackSites) :
    ∃ next, successors site = some next := by
  have checked := stack_graph_closed site member
  simp only [frameSiteClosed, Bool.and_eq_true] at checked
  exact Option.isSome_iff_exists.mp checked.1.2

end Discv5.NodeAdd.X86_64
