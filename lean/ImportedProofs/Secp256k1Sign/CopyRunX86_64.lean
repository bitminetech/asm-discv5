import ImportedProofs.Secp256k1Sign.CopyPayloadX86_64

namespace Discv5.IDSign.X86_64
open Discv5.IDVerify.X86_64 (PayloadPart copySetup copy_setup_effect digestSetup digest_setup_effect)


open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Copy.X86_64 (Entry Completed)

def Piece.setup : Piece → List Instr
  | .domain => entry
  | .challenge => copySetup .challenge
  | .ephemeral => copySetup .ephemeral
  | .destination => copySetup .destination

def Piece.setupOffset : Piece → Nat
  | .domain => 0
  | .challenge => 0x34
  | .ephemeral => 0x44
  | .destination => 0x54

theorem Piece.setup_supported (part : Piece) (layout : LinkLayout) :
    checkPath layout part.setupOffset part.setup = true := by
  cases part
  · exact entry_supported layout
  · exact copy_setup_supported layout .challenge
  · exact copy_setup_supported layout .ephemeral
  · exact copy_setup_supported layout .destination

theorem Piece.setup_live (part : Piece) (s : Cpu) (live : s.ms = none) :
    (execute part.setup s).ms = none := by
  cases part
  · exact (entry_effect s live).live
  · exact (copy_setup_effect .challenge s live).live
  · exact (copy_setup_effect .ephemeral s live).live
  · exact (copy_setup_effect .destination s live).live

theorem Piece.setup_pc (part : Piece) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 part.setupOffset) :
    (execute part.setup s).rip = base + BitVec.ofNat 64 part.edge.offset := by
  cases part <;> simp only [Piece.setup]
  · rw [(entry_effect s live).pc, pc]
    simp [Piece.setupOffset, Piece.edge, Edge.offset]
  · rw [(copy_setup_effect .challenge s live).pc, pc, BitVec.add_assoc]
    rfl
  · rw [(copy_setup_effect .ephemeral s live).pc, pc, BitVec.add_assoc]
    rfl
  · rw [(copy_setup_effect .destination s live).pc, pc, BitVec.add_assoc]
    rfl

open Discv5.IDVerify.X86_64 (CopyAccess CopySchedule scheduled_copy)
open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Discv5.Copy.X86_64 (code source stack destination continuation readBytes kept)

private theorem copy_read_bytes {a b : Mem} (p : Val) (n : Nat)
    (same : ∀ i < n, a.read (p + BitVec.ofNat 64 i) = b.read (p + BitVec.ofNat 64 i)) :
    readBytes a p n = readBytes b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [readBytes]
    congr 1
    · simpa using same 0 (by omega)
    · apply ih
      intro i within
      rw [BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + i) (by omega)

open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem Piece.run_scheduled (part : Piece) {layout : LinkLayout} {base : Val} {s : Cpu}
    {parent : Authority} {g : Discv5.Copy.X86_64.Grants} {outer : BorrowScope}
    (pc : s.rip = base + BitVec.ofNat 64 part.setupOffset) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (codeAccess : CodeAuthority (chunks layout) base parent)
    (rights : ScopedAuthority outer parent)
    (imageHeld : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i))
    (grants : DataGrants parent part.setup s)
    (spill : ∀ p, DataByte ⟨true, (execute part.setup s).regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ parent.writable p)
    (target : canonical (base + BitVec.ofInt 64 (part.edge.destinationOffset layout)) = true)
    (sourceApart : let ready := execute part.setup s
      ∀ i < ready.regs.rdx.toNat, ∀ j < 8,
        ready.regs.rsi + BitVec.ofNat 64 i ≠ ready.regs.rsp - 8#64 + BitVec.ofNat 64 j)
    (admitted : Entry g (part.edge.enter layout base (execute part.setup s)))
    (held : let child := part.edge.enter layout base (execute part.setup s)
      ∀ p, (code child).Contains p ∨ (source child).Contains p ∨ (stack child).Contains p ∨
        (Discv5.Copy.X86_64.destination child).Contains p → outer.protected p)
    (writeScoped : ∀ p, g.writable p → outer.exclusive p)
    (env : Environment outer) (tick : Nat) (actual : Mem)
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    let ready := execute part.setup s
    let child := part.edge.enter layout base ready
    let setup := parentTrace part.setup s ++
      [(ready.rip, part.edge.branch layout, [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]
    ∃ childMemory out events,
      LinkedSchedule (family base layout) parent env tick {s with mem := actual} setup {child with mem := childMemory} ∧
      CopySchedule env child.rip (continuation child) (tick + setup.length) {child with mem := childMemory} events out ∧
      CopyResult part base ready out ∧ events.length = ready.regs.rdx.toNat + 4 ∧
      (∀ p, outer.protected p → ¬(Discv5.Copy.X86_64.destination child).Contains p →
        (∀ i < 8, p ≠ ready.regs.rsp - 8#64 + BitVec.ofNat 64 i) → out.mem.read p = ready.mem.read p) ∧
      (∀ e ∈ events, CopyAccess outer e) ∧ (∃ serial, Completed child serial events) := by
  let ready := execute part.setup s
  have readyLive := part.setup_live s live
  have setup := path_replay (part.setup_supported layout) pc image codeAccess grants readyLive
  have readyImage := setup.keeps_code ⟨codeAccess.code, codeAccess.separate⟩ image
  have jump := part.edge.replay (part.setup_pc s base live pc) readyLive readyImage codeAccess spill target
  have outerPath := setup.append jump
  obtain ⟨childMemory, prefixRun, agrees⟩ := outerPath.scheduled env rights
    (fun _ i fit => imageHeld i fit) tick actual agree
  obtain ⟨out, events, ran, returned, sp, result, registers, running, forward, size, bytes, frame, access, serial⟩ :=
    scheduled_copy admitted held writeScoped env _ childMemory agrees
  have restored : out.regs.rsp = ready.regs.rsp := by
    rw [sp]
    change ready.regs.get .rsp - 8#64 + 8#64 = ready.regs.rsp
    exact BitVec.sub_add_cancel _ _
  have callFrame (p : Val) (outside : ∀ i < 8, p ≠ ready.regs.rsp - 8#64 + BitVec.ofNat 64 i) :
      (part.edge.enter layout base ready).mem.read p = ready.mem.read p := by
    change (ready.mem.writeSize .q _ _).read p = _
    rw [Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
    exact outside
  have ordered : readBytes (part.edge.enter layout base ready).mem ready.regs.rsi ready.regs.rdx.toNat =
      readBytes ready.mem ready.regs.rsi ready.regs.rdx.toNat := by
    apply copy_read_bytes
    exact fun i within => callFrame _ (sourceApart i within)
  exact ⟨childMemory, out, events, prefixRun, ran,
    ⟨returned.trans (part.return_slot layout base ready), restored, result, registers, bytes.trans ordered, running, forward⟩,
    size, (fun p seen away spillApart => (frame p seen away).trans (callFrame p spillApart)), access, serial⟩

end Discv5.IDSign.X86_64
