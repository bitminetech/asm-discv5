import ImportedProofs.Discv5ChallengeNew.RISCV64.CalleePublic

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Random.RISCV64 (entered entry_registers outputRegion wrapperRegion shaAddress)
open Discv5.MessageDecrypt.RISCV64 (childView restoreRights)

variable {store : Discv5.StoreBE.RISCV64.Placement} {plan : Timeline layout ordinary}
  {start : Nat} {code : List instruction} {out : RegisterMachine} {t : CPU}

abbrev Events := List Crypto.RISCV64.Access

/-- The fixed sites and the conditional load determine the fetch order.
The lists of data accesses are taken from the register state at each
block entry. Calls retain their own observation types. -/
structure Observation where
  base : Addr
  resume : Addr
  save : Events
  sender : List Discv5.Copy.RISCV64.Access
  endpoint : List Discv5.Copy.RISCV64.Access
  clock : Events
  iv : Events
  protocol : List Discv5.Copy.RISCV64.Access
  fixed : Events
  nonce : List Discv5.Copy.RISCV64.Access
  size : Events
  idNonce : Events
  scan : List Discv5.NodeFind.RISCV64.Access
  branch : List instruction
  selection : Events
  encode : List Discv5.StoreBE.RISCV64.Access
  restore : Events

def localData (block : List Site) (t : CPU) : Events :=
  dataTrace (block.filterMap Discv5.Random.RISCV64.projectedInstruction) t

def observe (linked : LinkedImage) (s stamp header size selected restore : CPU) (iv idNonce : Events)
    (scan : List Discv5.NodeFind.RISCV64.Access) (encode : List Discv5.StoreBE.RISCV64.Access) :
    Observation :=
  ⟨wrappedAddress linked, s.reg 1, localData prologueBlock s, Field.sender.events linked s,
    Field.endpoint.events linked s, localData clockBlock stamp, iv, Field.protocol.events linked s,
    localData nonceBlock header, Field.nonce.events linked s, localData idNonceBlock size, idNonce,
    scan, lookupCode selected, lookupAccess selected, encode, localData restoreBlock restore⟩

/-- A decomposition of one first-return execution, retaining the register states
at the data-dependent instructions and the observations of the nested calls. -/
structure Recording (plan : Timeline layout ordinary) (p : Placement) (copy : CopyMap)
    (store : Discv5.StoreBE.RISCV64.Placement) (linked : LinkedImage) (s : CPU)
    (initial out : RegisterMachine) (code : List instruction) (t : CPU) where
  whole : FullRun plan p copy store linked s initial out code t
  front : List instruction
  head : List instruction
  body : List instruction
  tail : List instruction
  a : RegisterMachine
  b : RegisterMachine
  c : RegisterMachine
  u : CPU
  v : CPU
  w : CPU
  first : FirstRun plan 0 copy linked s initial a front u
  header : HeaderRun plan (0 + front.length) copy linked s initial a u b head v
  second : SecondRun plan (0 + front.length + head.length) copy linked s initial b v c body w
  finish : TailRun plan (0 + front.length + head.length + body.length) p store linked s initial c w out tail t
  join : code = front ++ (head ++ (body ++ tail))
  saved : RegisterMachine
  identityCode : List instruction
  stamp : CPU
  identity : IdentityRun plan 0 copy linked s initial saved identityCode stamp
  ivChild : RegisterMachine
  firstDraw : List instruction
  ivEvents : Events
  ivResult : CPU
  clockRun : ExecutionAt plan (s.reg 1) (0 + identityCode.length) saved (setupCode clockBlock 2) ivChild
  iv : DrawRun plan (0 + identityCode.length + (setupCode clockBlock 2).length)
    copy linked s initial ivChild (clockNext linked stamp) .iv a firstDraw ivEvents ivResult
  frontCode : front = firstCode identityCode firstDraw
  frontResult : u = restoreRights (clockNext linked stamp) ivResult
  protocolChild : RegisterMachine
  protocolLast : RegisterMachine
  copied : RegisterMachine
  protocolBody : List instruction
  nonceChild : RegisterMachine
  nonceLast : RegisterMachine
  nonceBody : List instruction
  prepare : ExecutionAt plan (s.reg 1) (0 + front.length) a openProtocol protocolChild
  protocol : CopyRun plan (0 + front.length + openProtocol.length) copy linked s initial
    protocolChild (protocolNext linked u) .protocol protocolLast copied protocolBody
  fixed : ExecutionAt plan (s.reg 1) (0 + front.length + openProtocol.length + protocolBody.length)
    copied (setupCode nonceBlock 4) nonceChild
  nonce : CopyRun plan (0 + front.length + openProtocol.length + protocolBody.length +
    (setupCode nonceBlock 4).length) copy linked s initial nonceChild
    (nonceNext linked (copyResult layout (protocolNext linked u) protocolLast)) .nonce nonceLast b nonceBody
  headCode : head = headerCode protocolBody nonceBody
  headResult : v = copyResult layout (nonceNext linked (copyResult layout (protocolNext linked u)
    protocolLast)) nonceLast
  idChild : RegisterMachine
  secondDraw : List instruction
  idEvents : Events
  idResult : CPU
  size : ExecutionAt plan (s.reg 1) (0 + front.length + head.length) b (setupCode idNonceBlock 5) idChild
  draw : DrawRun plan (0 + front.length + head.length + (setupCode idNonceBlock 5).length)
    copy linked s initial idChild (idNonceNext linked v) .idNonce c secondDraw idEvents idResult
  bodyCode : body = secondCode secondDraw
  bodyResult : w = restoreRights (idNonceNext linked v) idResult
  findChild : RegisterMachine
  returned : RegisterMachine
  storeChild : RegisterMachine
  scanCode : List instruction
  selected : CPU
  last : RegisterMachine
  written : RegisterMachine
  storeEvents : List Discv5.StoreBE.RISCV64.Access
  storeCode : List instruction
  search : SearchRun plan (0 + front.length + head.length + body.length) p linked s initial c w
    findChild returned storeChild scanCode selected
  encode : StoreRun plan (0 + front.length + head.length + body.length + (searchCode scanCode selected).length)
    store linked s initial storeChild (beforeStore linked selected) last written storeEvents storeCode
  leave : ExecutionAt plan (s.reg 1) (0 + front.length + head.length + body.length +
    (searchCode scanCode selected).length + storeCode.length) written returnCode out
  restored : Restored s (afterLookup layout last (beforeStore linked selected))
  tailResult : t = returnCPU (afterLookup layout last (beforeStore linked selected))
  tailCodeEq : tail = tailCode scanCode selected storeCode

noncomputable def Recording.observation (r : Recording plan p copy store linked s initial out code t) :=
  observe linked s r.stamp (copyResult layout (protocolNext linked r.u) r.protocolLast) r.v
    r.selected (afterLookup layout r.last (beforeStore linked r.selected)) r.ivEvents r.idEvents
    (fullTrace p r.findChild (lookupBase linked)) r.storeEvents

theorem FullRun.record (run : FullRun plan p copy store linked s initial out code t) :
    Nonempty (Recording plan p copy store linked s initial out code t) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, first, header, second, finish, join⟩ := run.trace
  obtain ⟨_, _, _, _, _, _, _, identity, clock, iv, frontCode, frontResult⟩ := first.trace
  obtain ⟨_, _, _, _, _, _, _, prepare, protocol, fixed, nonce, headCode, headResult⟩ := header.trace
  obtain ⟨_, _, _, _, size, draw, bodyCode, bodyResult⟩ := second.trace
  obtain ⟨_, _, _, _, _, _, _, _, _, search, encode, leave, restored, tailResult, tailCodeEq⟩ := finish.trace
  exact ⟨⟨run, _, _, _, _, _, _, _, _, _, _, first, header, second, finish, join,
    _, _, _, identity, _, _, _, _, clock, iv, frontCode, frontResult,
    _, _, _, _, _, _, _, prepare, protocol, fixed, nonce, headCode, headResult,
    _, _, _, _, size, draw, bodyCode, bodyResult,
    _, _, _, _, _, _, _, _, _, search, encode, leave, restored, tailResult, tailCodeEq⟩⟩

end Discv5.ChallengeNew.RISCV64
