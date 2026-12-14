import ImportedProofs.Discv5ChallengeNew.RISCV64.PacketFields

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

def openProtocol := protocolCode ++ [(edge 3).instr]
def headerCode (left right : List instruction) :=
  openProtocol ++ (left ++ (setupCode nonceBlock 4 ++ right))

def HeaderTrace (plan : Timeline layout ordinary) (start : Nat) (copy : CopyMap)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU)
    (out : RegisterMachine) (code : List instruction) (t : CPU) : Prop :=
  ∃ child first a left b last right,
    let pos := start + openProtocol.length
    let after := copyResult layout (protocolNext linked current) first
    ExecutionAt plan (s.reg 1) start m openProtocol child ∧
    CopyRun plan pos copy linked s initial child (protocolNext linked current) .protocol first a left ∧
    ExecutionAt plan (s.reg 1) (pos + left.length) a (setupCode nonceBlock 4) b ∧
    CopyRun plan (pos + left.length + (setupCode nonceBlock 4).length)
      copy linked s initial b (nonceNext linked after) .nonce last out right ∧
    code = headerCode left right ∧ t = copyResult layout (nonceNext linked after) last

structure HeaderRun (plan : Timeline layout ordinary) (start : Nat) (copy : CopyMap)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU)
    (out : RegisterMachine) (code : List instruction) (t : CPU) : Prop where
  trace : HeaderTrace plan start copy linked s initial m current out code t
  execution : ExecutionAt plan (s.reg 1) start m code out
  length : code.length = 144
  effects : NativeEffects m out
  state : CallerState layout ordinary linked s initial out t
  pc : t.pc = resumePC linked Field.nonce.index
  cursor : t.reg 10 = cell s 109
  locals : Locals s t
  fields : WithNonce s t
  saved : SavedFrame s t
  count : t.mem.read64 (cpuRoot s + 144#64) = current.mem.read64 (cpuRoot s + 144#64)

theorem header_run (ctx : Context layout ordinary p copy store linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (pc : current.pc = resumePC linked Draw.iv.index) (locals : Locals s current)
    (fields : WithIV s current) (saved : SavedFrame s current)
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ out code t, HeaderRun plan start copy linked s initial m current out code t := by
  obtain ⟨child, setup, ready, live, args, mem, eff⟩ := protocol_setup ctx.entry before pc locals plan start
  let pos := start + openProtocol.length
  obtain ⟨first, a, left, protocol⟩ := copy_run ctx.entry ctx.copyPlatform ctx.copyImage ready live args plan pos
  obtain ⟨b, mid, prepared, regs, next, write, fixed, effects⟩ :=
    nonce_setup ctx.entry protocol.state protocol.post.pc protocol.post.cursor protocol.post.locals
      plan (pos + left.length)
  obtain ⟨last, out, right, nonce⟩ := copy_run ctx.entry ctx.copyPlatform ctx.copyImage prepared regs next
    plan (pos + left.length + (setupCode nonceBlock 4).length)
  have keep := (Retains.of_mem (s := s) 88 mem).trans (protocol.post.retains ctx.entry) (by decide)
  have partA : WithProtocol s (copyResult layout (protocolNext linked current) first) :=
    ⟨fields.lift keep (by decide), protocol_bytes ctx.entry protocol.post⟩
  have partB : WithFixed s (nonceNext linked (copyResult layout (protocolNext linked current) first)) :=
    ⟨partA.lift (write.retain ctx.entry) (by decide), fixed⟩
  have saved' : SavedFrame s (protocolNext linked current) := by intro x h; rw [mem]; exact saved x h
  refine ⟨_, _, _, ⟨_, _, _, _, _, _, _, setup, protocol, mid, nonce, rfl, rfl⟩,
    setup.append (protocol.execution.append (mid.append nonce.execution)), ?_,
    ((eff.trans protocol.effects).trans effects).trans nonce.effects,
    nonce.state, nonce.post.pc, nonce.post.cursor, nonce.post.locals,
    ⟨partB.lift (nonce.post.retains ctx.entry) (by decide), nonce_bytes nonce.post⟩,
    nonce.post.spills ctx.entry (write.saved ctx.entry (protocol.post.spills ctx.entry saved')), ?_⟩
  · simp only [headerCode, List.length_append, nonce.length, protocol.length]
    rfl
  · rw [nonce.post.counter_kept ctx.entry, write.counter ctx.entry, protocol.post.counter_kept ctx.entry, mem]

end Discv5.ChallengeNew.RISCV64
