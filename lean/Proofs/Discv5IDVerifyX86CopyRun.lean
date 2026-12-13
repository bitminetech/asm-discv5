import Proofs.Discv5IDVerifyX86CopyFrame

namespace Discv5.IDVerify.X86_64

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
  | .challenge => 0x3b
  | .ephemeral => 0x4b
  | .destination => 0x5b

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem Piece.run_from_parent (part : Piece) {layout : LinkLayout} {base : Val} {a : Authority}
    {s : Cpu} (pc : s.rip = base + BitVec.ofNat 64 part.setupOffset) (live : s.ms = none)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grants : DataGrants a part.setup s)
    (spill : ∀ p, DataByte ⟨true, (execute part.setup s).regs.get .rsp - 8#64, 8⟩ p →
      canonical p = true ∧ a.writable p)
    (target : canonical (base + BitVec.ofInt 64 (part.edge.destinationOffset layout)) = true)
    (sourceApart : let ready := execute part.setup s
      ∀ i < (ready.regs.get .rdx).toNat, ∀ j < 8,
        ready.regs.get .rsi + BitVec.ofNat 64 i ≠ ready.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
    (entry : Entry (copyGrants a) (part.edge.enter layout base (execute part.setup s))) :
    let ready := execute part.setup s
    let child := part.edge.enter layout base ready
    ∃ out trace,
      LinkedReplay (family base layout) a s
        (parentTrace part.setup s ++ [(ready.rip, part.edge.branch layout,
          [⟨true, ready.regs.get .rsp - 8#64, 8⟩])]) child ∧
      Completed child out trace ∧ CopyResult part base ready out ∧
      trace.length = (ready.regs.get .rdx).toNat + 4 ∧
      (∀ p, ¬(Discv5.Copy.X86_64.destination child).Contains p →
        (∀ i < 8, p ≠ ready.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) → out.mem.read p = ready.mem.read p) := by
  have readyLive := part.setup_live s live
  have setup := path_replay (part.setup_supported layout) pc image code grants readyLive
  have readyImage := setup.keeps_code ⟨code.code, code.separate⟩ image
  obtain ⟨out, trace, call, completed, result, size, _, _⟩ :=
    part.copy (part.setup_pc s base live pc) readyLive readyImage code spill target sourceApart entry
  exact ⟨out, trace, setup.append call, completed, result, size,
    fun p offDestination offSpill => part.copy_frame entry completed p offDestination offSpill⟩

end Discv5.IDVerify.X86_64
