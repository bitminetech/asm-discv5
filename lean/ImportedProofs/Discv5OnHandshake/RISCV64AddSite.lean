import ImportedProofs.Discv5OnHandshake.RISCV64RouteRun
import ImportedProofs.Discv5OnHandshake.RouteBind
import ImportedProofs.Discv5OnHandshake.RISCV64Back
import ImportedProofs.Discv5PacketEncode.RISCV64Platform
import Proofs.Discv5OnAddNodeTable
import Equal.Discv5NodeAddRISCV64

noncomputable section

namespace Discv5.OnAddNode.Handshake.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeAdd.RISCV64

open Discv5.OnHandshake (Pointers route route_valid route_sp EmbeddedAt field publication)
open Discv5.OnHandshake.RISCV64 (AtChild Arguments actual Resume Back)
open Discv5.PacketEncode.RISCV64 (fixedRegs ramView view_word)
open Discv5.OnAddNode.RISCV64 (NodeResult atBase)

set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {base : Address} {l : SendMessage.Layout} {msg : SendMessage.Input}
  {q : Pointers} {i : OnHandshake.Input} {s : Machine} {p : Placement}
  {r : ENRDecode.CheckedRecord}

structure AddHost (l : Layout) (p : Placement) (s : Machine) (base : Address) : Prop where
  callerLoaded : Loaded p s base linkedBytes
  childLoaded : ∀ child, Loaded p s (childPC base child) (childBytes child)
  logLoaded : Discv5.LogDistance.RISCV64.LoadedImage (view p s) (logCode base).base
  lanLoaded : Loaded p s (lanCode base).base Discv5.IPLAN.RISCV64.imageBytes
  prefixLoaded : Loaded p s (prefixCode base).base Discv5.Model.PrefixEqual.RISCV64.linkedBytes
  textValid : ∀ r ∈ codeRegions base, r.Valid
  codeBelow : 7664 ≤ base.toNat
  alignment : base.toNat % 4 = 0
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  linkAligned : (continuation s).toNat % 2 = 0
  linkExecutable : p.executable (continuation s)
  linkOutside : ¬Text base (continuation s)
  platform : Boundary p s base
  textStack : ∀ t ∈ codeRegions base, l.stack.Disjoint t
  textState : ∀ t ∈ codeRegions base, l.stateRegion.Disjoint t
  linkBytes : ∀ i < 4, ¬l.stack.Contains (continuation s + BitVec.ofNat 64 i) ∧
    ¬l.stateRegion.Contains (continuation s + BitVec.ofNat 64 i)

theorem add_site (call : AtChild base l q .add s)
    (work : q.work = l.scratch.base) (ptr : (ramView p s).read64 (l.scratch.base+8) = l.state)
    (host : AddHost (route l i) p s (OnHandshake.RISCV64.childPC base (OnHandshake.RISCV64.targetChild .add)))
    (table : TableSame (tableView p s) i.table)
    (p4 : i.table.policy.ipv4Prefix.toNat ≤ 32) (p6 : i.table.policy.ipv6Prefix.toNat ≤ 128) :
    NodeSite (route l i) p s (OnHandshake.RISCV64.childPC base (OnHandshake.RISCV64.targetChild .add)) := by
  have a := call.args.2
  simp only [Arguments,actual,OnHandshake.Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    and_true,work] at a
  have state : stateBase p s = l.state := by
    rw [stateBase,IPFits.RISCV64.stateBase,← view_word,IPFits.RISCV64.context,a.1]
    exact ptr
  exact {
    x10 := a.1
    x11 := a.2.1
    x12 := a.2.2
    x2 := by rw [route_sp]; exact call.sp
    pc := call.pc
    linkReg := by rw [continuation,call.link]; rfl
    stateAt := state
    prefix4 := by rw [table.policy]; exact p4
    prefix6 := by rw [table.policy]; exact p6
    callerLoaded := host.callerLoaded
    childLoaded := host.childLoaded
    logLoaded := host.logLoaded
    lanLoaded := host.lanLoaded
    prefixLoaded := host.prefixLoaded
    textValid := host.textValid
    codeBelow := host.codeBelow
    alignment := host.alignment
    saved := host.saved
    linkAligned := host.linkAligned
    linkExecutable := host.linkExecutable
    linkOutside := host.linkOutside
    platform := host.platform
    textStack := host.textStack
    textState := host.textState
    linkBytes := host.linkBytes }

end Discv5.OnAddNode.Handshake.RISCV64
