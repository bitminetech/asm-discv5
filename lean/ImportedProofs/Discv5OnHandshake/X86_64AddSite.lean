import ImportedProofs.Discv5OnHandshake.X86_64RouteRun
import ImportedProofs.Discv5OnHandshake.RouteBind
import ImportedProofs.Discv5OnHandshake.X86_64Back
import ImportedProofs.Discv5PacketEncode.X86_64Platform
import Proofs.Discv5OnAddNodeTable
import Equal.Discv5NodeAddX86_64

namespace Discv5.OnAddNode.Handshake.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64

open Discv5.OnHandshake (Pointers route route_valid route_sp EmbeddedAt field publication)
open Discv5.OnHandshake.X86_64 (AtChild Arguments actual Resume Back)
open Discv5.PacketEncode.X86_64 (fixedRegs)
open Discv5.OnAddNode.X86_64 (NodeResult atBase)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {base : Address} {l : SendMessage.Layout} {msg : SendMessage.Input}
  {q : Pointers} {i : OnHandshake.Input} {s : Cpu} {g : Grants}
  {r : ENRDecode.CheckedRecord}

structure AddHost (l : Layout) (g : Grants) (s : Cpu) : Prop where
  ownImage : ImageLoaded s.rip s.mem
  endpointImage : Discv5.ENREndpoint.X86_64.ImageLoaded (childPC s.rip .endpoint) s.mem
  equalImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (childPC s.rip .equal) s.mem
  findImage : Discv5.NodeFind.X86_64.ImageLoaded (childPC s.rip .find) s.mem
  fitsImage : Discv5.IPFits.X86_64.ImageLoaded (childPC s.rip .fits) s.mem
  bucketImage : Discv5.Bucket.X86_64.ImageLoaded (childPC s.rip .bucket) s.mem
  countImage : Discv5.Model.NodeCount.X86_64.ImageLoaded (childPC s.rip .count) s.mem
  zeroImage : Discv5.Zero.X86_64.ImageLoaded (childPC s.rip .zero) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (childPC s.rip .copy) s.mem
  logImage : Discv5.LogDistance.X86_64.ImageLoaded (logCode s).base s.mem
  lanImage : Discv5.IPLAN.X86_64.ImageLoaded (lanCode s).base s.mem
  prefixImage : Discv5.Model.PrefixEqual.X86_64.ImageLoaded (prefixCode s).base s.mem
  codeBelow : 8544 ≤ s.rip.toNat
  codeValid : ∀ r ∈ codeRegions s, r.Valid
  codeGrant : ∀ r ∈ codeRegions s, Executable g r
  returnCanonical : canonical (continuation s) = true
  returnExecutable : g.exec (continuation s)
  returnOutside : ∀ r ∈ codeRegions s, ¬r.Contains (continuation s)
  readStack : Readable g l.stack
  writeStack : Writable g l.stack
  readState : Readable g l.stateRegion
  writeState : Writable g l.stateRegion
  readWorkspace : Readable g l.workspace
  textStack : ∀ t ∈ codeRegions s, l.stack.Disjoint t
  textState : ∀ t ∈ codeRegions s, l.stateRegion.Disjoint t
  linkBytes : ∀ i < 1, ¬l.stack.Contains (continuation s + BitVec.ofNat 64 i) ∧
    ¬l.stateRegion.Contains (continuation s + BitVec.ofNat 64 i)

theorem add_site (call : AtChild base l q .add s)
    (work : q.work = l.scratch.base) (ptr : (byteView s.mem).read64 (l.scratch.base+8) = l.state)
    (host : AddHost (route l i) g s)
    (table : TableSame (view s) i.table)
    (p4 : i.table.policy.ipv4Prefix.toNat ≤ 32) (p6 : i.table.policy.ipv6Prefix.toNat ≤ 128) :
    NodeSite (route l i) g s := by
  have a := call.args.2
  simp only [Arguments,actual,OnHandshake.Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true,work] at a
  have state : stateBase s = l.state := by
    rw [stateBase,show scratchBase s = l.scratch.base from a.1,Crypto.X86_64.byteView_read64]
    exact ptr
  exact {
    scratchAt := a.1
    outputAt := a.2.1
    recordAt := a.2.2
    spAt := by rw [route_sp]; exact call.sp
    running := call.live
    directionClear := call.forward
    stateAt := state
    prefix4 := by rw [table.policy]; exact p4
    prefix6 := by rw [table.policy]; exact p6
    ownImage := host.ownImage
    endpointImage := host.endpointImage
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
    codeBelow := host.codeBelow
    codeValid := host.codeValid
    codeGrant := host.codeGrant
    returnCanonical := host.returnCanonical
    returnExecutable := host.returnExecutable
    returnOutside := host.returnOutside
    readStack := host.readStack
    writeStack := host.writeStack
    readState := host.readState
    writeState := host.writeState
    readWorkspace := host.readWorkspace
    textStack := host.textStack
    textState := host.textState
    linkBytes := host.linkBytes }

end Discv5.OnAddNode.Handshake.X86_64
