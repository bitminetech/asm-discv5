import ImportedProofs.Discv5SendWhoareyouRISCV64.Observed
import Equal.Discv5SendPacketRISCV64
import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure LinkedCall (binary : Binary) (base : Addr) (call : Callee) (s : CPU)
    (layout : TranslatedMemory) (before after : RegisterMachine) : Prop where
  atSite : s.pc = base + BitVec.ofNat 64 call.site
  beforeView : VirtualState layout before s
  afterView : VirtualState layout after (call.enter binary base s)
  retired : ∃ ast, stepScalar.run before = .ok (some ast) after ∧ Fetched before 4 ast ∧
    aesInstruction (4, ast) = some (call.operation binary)
  unchangedSystem : SystemRegistersAgree before after
  frame : RAMFrame layout.owned before after
  effects : NativeEffects before after

theorem Callee.linked {binary : Binary} {layout : TranslatedMemory} {base : Addr} {s : CPU}
    {m : RegisterMachine} (call : Callee)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance 4).pc))
    (fetch : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance 4).pc) s)
    (loaded : binary.loaded base s)
    (pc : s.pc = base + BitVec.ofNat 64 call.site)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (grant : (Access.fetch s.pc 4).permitted s.mem = true) :
    ∃ after, LinkedCall binary base call s layout m after := by
  obtain ⟨ast, after, run, width, instruction, result, stable, frame, effects⟩ :=
    call.retire view profile nextProfile fetch data loaded pc even executable grant
  exact ⟨after, pc, view, result, ⟨ast, run, width, instruction⟩, stable, frame, effects⟩

theorem Callee.scheduled_link {binary : Binary} {layout : TranslatedMemory} {base : Addr}
    {s initial : CPU} {m entered : RegisterMachine} {ordinary : Addr → Prop}
    (call : Callee) (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (loaded : binary.loaded base s) (pc : s.pc = base + BitVec.ofNat 64 call.site)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (grant : (Access.fetch s.pc 4).permitted s.mem = true)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ child ast,
      LinkedCall binary base call s layout (applyPeer m peer) child ∧
      ObservedJump layout ordinary initial base call m peer ast child ∧
      SystemRegistersAgree entered child ∧ RAMFrame ordinary entered child := by
  let advanced := applyPeer m peer
  have stable := system.trans (applyPeer_sys m peer)
  have frames := metadata.trans (applyPeer_frame m peer)
  have projected := applyPeer_view view peer
  obtain ⟨fetch, data⟩ := platform.ram advanced s stable rights frames projected
  obtain ⟨child, linked⟩ := call.linked projected (platform.native advanced stable)
    (platform.native _ (stable.trans (SystemRegistersAgree.setNextPC advanced _))) fetch (data 4)
    loaded pc even executable grant
  obtain ⟨ast, retired, width, parsed⟩ := linked.retired
  have path : ObservedJump layout ordinary initial base call m peer ast child := by
    unfold ObservedJump
    rw [← pc]
    have allowed : ((call.operation binary).accesses s).all (Access.permitted s.mem) = true := by
      change [Access.fetch s.pc 4].all (Access.permitted s.mem) = true
      simp [grant]
    exact ObservedPath.cons (op := call.operation binary) projected retired width parsed rights allowed
      (by rw [call.enter_state binary base s pc]; exact linked.afterView)
      linked.frame linked.effects (.nil _)
  exact ⟨child, ast, linked, path,
    stable.trans linked.unchangedSystem, frames.trans (frame_widen linked.frame platform.ownsOrdinary)⟩

theorem linked_copy {binary : Binary} {base : Addr} {call : Callee} {s : CPU}
    {layout : TranslatedMemory} {before child : RegisterMachine}
    (linked : LinkedCall binary base call s layout before child)
    {p : Discv5.Copy.RISCV64.Placement}
    (entry : Discv5.Copy.RISCV64.Entry p (call.target binary base) child) :
    ∃ out events, Discv5.Copy.RISCV64.Call (call.target binary base) child out events ∧
      events.length = 7 * (Discv5.Copy.RISCV64.output child).size + 2 ∧
      out.regs.get? .PC = some (call.resume base) ∧
      Discv5.Copy.RISCV64.Kept child out ∧ RAMFrame p.ordinary child out ∧
      Discv5.Copy.RISCV64.inputBytes p out (Discv5.Copy.RISCV64.output child).size
        (Discv5.Copy.RISCV64.pointer child) =
        Discv5.Copy.reference (Discv5.Copy.RISCV64.disclosed p child) ∧
      out.regs.get? .x10 = some (Discv5.Copy.RISCV64.pointer child + Discv5.Copy.RISCV64.count child) := by
  let verified := _root_.RISCV64.discv5_copy.equal
  obtain ⟨⟨out, events, run, length⟩, _, _⟩ := verified.termination _ _ _ entry
  have link : Discv5.Copy.RISCV64.link child = call.resume base := by
    have known := linked.afterView.regs.gprs 1
    rw [show readGpr child 1 = (child.regs.get? .x1).map id from rfl, Option.map_id] at known
    rw [entry.linkRegister] at known
    rw [Option.some.inj known]
    change (s.put 1 (call.resume base)).reg 1 = call.resume base
    simp [reg_put]
  obtain ⟨kept, _, returned⟩ := verified.abi _ _ _ _ _ entry run
  obtain ⟨_, _, _, _, frame⟩ := verified.memorySafety _ _ _ _ _ entry run
  exact ⟨out, events, run, length, link ▸ returned, kept, frame, verified.reference _ _ _ _ _ entry run⟩

theorem linked_send {binary : Binary} {base : Addr} {s : CPU}
    {layout : TranslatedMemory} {before child : RegisterMachine}
    (linked : LinkedCall binary base .sendPacket s layout before child)
    {p : Discv5.Bucket.RISCV64.Placement} {actual : Nat}
    {destination : Discv5.SendPacket.Destination} {padding : Fin 32 → UInt8} {packet : ByteArray}
    (entry : Discv5.SendPacket.RISCV64.Entry p actual child (Callee.sendPacket.target binary base))
    (inputs : Discv5.SendPacket.RISCV64.Inputs p child destination padding packet) :
    ∃ out events, Discv5.SendPacket.RISCV64.Completed (Callee.sendPacket.target binary base) child out events ∧
      events.length ≤ 18000 ∧ out.regs.get? .PC = some (Callee.sendPacket.resume base) ∧
      out.regs.get? .x2 = child.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr out i = Discv5.Bucket.RISCV64.savedGpr child i) ∧
      RAMFrame p.ordinary child out ∧ Discv5.SendPacket.RISCV64.Unwritten p child out ∧
      Discv5.SendPacket.RISCV64.Result p child out destination padding packet := by
  let verified := _root_.RISCV64.discv5_send_packet.equal
  obtain ⟨out, events, completed, bound, _, _, _, _, _⟩ := verified.termination _ _ _ _ entry
  obtain ⟨ret, stack, saved⟩ := verified.abi _ _ _ _ _ _ entry completed
  obtain ⟨_, frame, preserved⟩ := verified.memorySafety _ _ _ _ _ _ entry completed
  have link : Discv5.LogDistance.RISCV64.link child = Callee.sendPacket.resume base := by
    have known := linked.afterView.regs.gprs 1
    rw [show readGpr child 1 = (child.regs.get? .x1).map id from rfl, Option.map_id] at known
    change (child.regs.get? .x1).getD 0 = Callee.sendPacket.resume base
    dsimp only [id] at known
    rw [known]
    change (s.put 1 (Callee.sendPacket.resume base)).reg 1 = Callee.sendPacket.resume base
    simp [reg_put]
  exact ⟨out, events, completed, bound, link ▸ ret, stack, saved, frame, preserved,
    verified.reference _ _ _ _ _ _ _ _ _ entry inputs completed⟩

end Discv5.SendWhoareyou.RISCV64
