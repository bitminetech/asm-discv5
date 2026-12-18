import Models.Discv5ShellOpenARM64MacOSImage
import Requirements.Discv5ShellSockaddrARM64
import Requirements.Discv5ShellEndpointARM64

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.MacOS

set_option maxHeartbeats 5000000

abbrev Slot := Fin 78

def pcAt (base : Address) (i : Slot) : Address := base + BitVec.ofNat 64 (i.val * 4)
def sockaddrBase (base : Address) : Address := base - 0x1f0
def endpointBase (base : Address) : Address := base - 0x140
def decoded (i : Slot) : Option Instr := decode (words .pinned)[i.val]!
def program (base : Address) : Program := Program.ofWords base (words .pinned) [] id

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Slot, let pc := pcAt base i
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = (words .pinned)[i.val]!

def page (a : Address) : Address := a &&& 0xfffffffffffff000

def stubCheck (b : Build) (op : Operation) : Bool :=
  let i := route b op
  match i.stubCode.map decode with
  | [some (.adr true rd delta), some (.ldr .W64 .X64 false rt (.Offset rn off)), some (.br target)] =>
    decide (rd = .gpr 16 ∧ rt = rd ∧ rn = rd ∧ target = rd ∧ page i.stub + delta + off = i.slot)
  | _ => false

def helperCheck (b : Build) (op : Operation) : Bool :=
  let i := route b op
  match i.helperCode with
  | [load, jump, data] =>
    decode load == some (.ldrLit .W32 false (.gpr 16) 8) &&
      decode jump == some (.b (common b - (i.helper + 4))) && decide (data.toNat = i.index)
  | _ => false

def commonCheck (b : Build) : Bool :=
  match (commonCode b).map decode with
  | [some (.adr true rc dc), some (.addSubImm .W64 .ADD dst src co false),
      some (.stp .W64 index ch (.PreIndex stackReg off)), some (.adr true rs ds),
      some (.ldr .W64 .X64 false v (.Offset a so)), some (.br target)] =>
    decide (rc = .gpr 17 ∧ dst = rc ∧ src = rc ∧ ch = rc ∧ index = .gpr 16 ∧ stackReg = .sp ∧
      off = -16 ∧ rs = index ∧ v = rs ∧ a = rs ∧ target = rs ∧
      page (common b) + dc + co.zeroExtend 64 = cookie b ∧ page (common b + 12) + ds + so = binder b)
  | _ => false

theorem loader (b : Build) : commonCheck b = true ∧
    ∀ op, stubCheck b op = true ∧ helperCheck b op = true := by
  constructor
  · cases b <;> decide +kernel
  · intro op
    cases b <;> cases op <;> decide +kernel

theorem decode_all (b : Build) : (words b).length = 80 ∧
    ((words b).take 78).all (fun w => (decode w).isSome) = true ∧
    (words b).drop 78 = [0xd503201f, 0xd503201f] := by cases b <;> decide +kernel

def destinations (b : Build) : List (Nat × Address) :=
  (words b).zipIdx.filterMap fun (word, i) =>
    match decode word with
    | some (.bl d) => some (4*i, linkBase b + BitVec.ofNat 64 (4*i) + d)
    | _ => none

theorem calls (b : Build) :
    destinations b = [(32, (route b .errnoAddress).stub), (124, (route b .socket).stub),
      (172, (route b .setOption).stub), (192, sockaddrBase (linkBase b)), (208, (route b .bind).stub),
      (236, (route b .name).stub), (252, endpointBase (linkBase b)), (272, (route b .close).stub)] := by
  cases b <;> decide +kernel

theorem children : decoded 48 = some (.bl (-688)) ∧ decoded 63 = some (.bl (-572)) := by
  decide +kernel

theorem fetch_word {base : Address} {mem : Memory} (loaded : ImageLoaded base mem)
    (i : Slot) : (program base).fetchMem mem (pcAt base i) = decoded i := by
  obtain ⟨aligned, exec, word⟩ := loaded i
  have absent : (program base).externAt? (pcAt base i) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, word, decoded]

end Discv5.ShellOpen.ARM64.MacOS
