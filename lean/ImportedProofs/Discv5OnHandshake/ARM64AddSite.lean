import ImportedProofs.Discv5OnHandshake.ARM64RouteRun
import ImportedProofs.Discv5OnHandshake.RouteBind
import ImportedProofs.Discv5OnHandshake.ARM64Back
import ImportedProofs.Discv5PacketEncode.ARM64Platform
import Proofs.Discv5OnAddNodeTable
import Equal.Discv5NodeAddARM64

namespace Discv5.OnAddNode.Handshake.ARM64
open Discv5.Baseline
open Arm64
open Discv5.OnAddNode.ARM64 (subgrant)
open Discv5.NodeAdd.ARM64

open Discv5.OnHandshake (Pointers route route_valid route_sp EmbeddedAt field publication)
open Discv5.OnHandshake.ARM64 (AtChild Arguments actual Resume Back)
open Discv5.PacketEncode.ARM64 (fixedRegs)
open Discv5.OnAddNode.ARM64 (NodeResult atBase)

set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {base : Address} {l : SendMessage.Layout} {msg : SendMessage.Input}
  {q : Pointers} {i : OnHandshake.Input} {s : State}
  {r : ENRDecode.CheckedRecord}

structure AddHost (l : Layout) (s : State) : Prop where
  ownImage : ImageLoaded s.pc s.mem
  enrImage : Discv5.ENREndpoint.ARM64.ImageLoaded (childPC s.pc .endpoint) s.mem
  equalImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (childPC s.pc .equal) s.mem
  findImage : Discv5.NodeFind.ARM64.ImageLoaded (childPC s.pc .find) s.mem
  fitsImage : Discv5.IPFits.ARM64.ImageLoaded (childPC s.pc .fits) s.mem
  bucketImage : Discv5.Bucket.ARM64.ImageLoaded (childPC s.pc .bucket) s.mem
  countImage : Discv5.Model.NodeCount.ARM64.ImageLoaded (childPC s.pc .count) s.mem
  zeroImage : Discv5.Zero.ARM64.ImageLoaded (childPC s.pc .zero) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (childPC s.pc .copy) s.mem
  logImage : Discv5.LogDistance.ARM64.ImageLoaded (logCode s).base s.mem
  lanImage : Discv5.IPLAN.ARM64.ImageLoaded (lanCode s).base s.mem
  prefixImage : Discv5.Model.PrefixEqual.ARM64.ImageLoaded (prefixCode s).base s.mem
  below : 8768 ≤ s.pc.toNat
  textValid : ∀ r ∈ codeRegions s, r.Valid
  returnAligned : (continuation s).toNat%4 = 0
  returnExec : s.mem.canExec (continuation s) 4 = true
  returnOutside : ∀ r ∈ codeRegions s, ¬r.Contains (continuation s)
  readStack : s.mem.canRead l.stack.base l.stack.size = true
  writeStack : s.mem.canWrite l.stack.base l.stack.size = true
  readState : s.mem.canRead l.stateRegion.base l.stateRegion.size = true
  writeState : s.mem.canWrite l.stateRegion.base l.stateRegion.size = true
  readWorkspace : s.mem.canRead l.workspace.base l.workspace.size = true
  textStack : ∀ t ∈ codeRegions s, l.stack.Disjoint t
  textState : ∀ t ∈ codeRegions s, l.stateRegion.Disjoint t
  linkBytes : ∀ i < 4, ¬l.stack.Contains (continuation s + BitVec.ofNat 64 i) ∧
    ¬l.stateRegion.Contains (continuation s + BitVec.ofNat 64 i)

theorem add_site (call : AtChild base l q .add s)
    (work : q.work = l.scratch.base) (ptr : s.mem.read64 (l.scratch.base+8) = l.state)
    (host : AddHost (route l i) s)
    (table : TableSame (view s) i.table)
    (p4 : i.table.policy.ipv4Prefix.toNat ≤ 32) (p6 : i.table.policy.ipv6Prefix.toNat ≤ 128) :
    NodeSite (route l i) s := by
  have a := call.args.2
  simp only [Arguments,actual,OnHandshake.Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true,work] at a
  have state : stateBase s = l.state := by
    rw [stateBase,show scratchBase s = l.scratch.base from a.1]
    exact ptr
  exact {
    scratchAt := a.1
    outputAt := a.2.1
    recordAt := a.2.2
    spAt := by rw [route_sp]; exact call.sp
    running := call.live
    stateAt := state
    prefix4 := by rw [table.policy]; exact p4
    prefix6 := by rw [table.policy]; exact p6
    ownImage := host.ownImage
    enrImage := host.enrImage
    equalImage := host.equalImage
    findImage := host.findImage
    fitsImage := host.fitsImage
    bucketImage := host.bucketImage
    countImage := host.countImage
    zeroImage := host.zeroImage
    copyImage := host.copyImage
    logImage := host.logImage
    lanImage := host.lanImage
    prefixImage := host.prefixImage
    below := host.below
    textValid := host.textValid
    returnAligned := host.returnAligned
    returnExec := host.returnExec
    returnOutside := host.returnOutside
    readStack := host.readStack
    writeStack := host.writeStack
    readState := host.readState
    writeState := host.writeState
    readWorkspace := host.readWorkspace
    textStack := host.textStack
    textState := host.textState
    linkBytes := host.linkBytes }

end Discv5.OnAddNode.Handshake.ARM64
