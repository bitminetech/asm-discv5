import ImportedProofs.Discv5PacketDecode.X86_64.AuthDispatch

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open EthLibPacket.Networking.Discv5 (NodeId)

def authSource (src width : Nat) : Instr :=
  if src = 0 then move .rsi .r15 else pointer .rsi .r15 (BitVec.ofNat 64 src) width

def authCopyArgs (dst dstWidth src srcWidth : Nat) (size : Val) : List Instr :=
  [pointer .rdi .r12 (BitVec.ofNat 64 dst) dstWidth, authSource src srcWidth, setCount .rdx size]

set_option maxRecDepth 12000 in
theorem auth_copy_state (s : Cpu) (live : s.ms = none)
    (dst dw src sw : Nat) (n : Val) (width : src = 0 → sw = 3) :
    let out := runLinear (authCopyArgs dst dw src sw n) s
    out.rip = s.rip + (BitVec.ofNat 64 dw + BitVec.ofNat 64 sw + 5#64) ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs.get .rdi = s.regs.get .r12 + BitVec.ofNat 64 dst ∧
    out.regs.get .rsi = s.regs.get .r15 + BitVec.ofNat 64 src ∧ out.regs.get .rdx = Value.trunc .d n ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r12 = s.regs.get .r12 ∧
    out.regs.get .r15 = s.regs.get .r15 := by
  by_cases zero : src = 0
  · have sw3 := width zero
    subst src
    subst sw
    simp [runLinear, authCopyArgs, authSource, step_pointer, step_move, count_loaded,
      live, Regs.get_set_ne, BitVec.add_assoc]
  · simp [runLinear, authCopyArgs, authSource, zero, step_pointer, count_loaded,
      live, Regs.get_set_ne, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem Entry.message_copy_args {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 503#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs 40 5 0 3 32) s) := by
  let ops := authCopyArgs 40 5 0 3 32
  have path : ReadyPath p initial packet.size
      ([503, 508, 511].zip ops) s := by
    simp only [ops, authCopyArgs, authSource, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
    refine ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
      .empty ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simp [step_pointer, live]) rfl,
      .empty ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simp [step_pointer, step_move, live]) rfl, trivial⟩
    · simp [step_pointer, live, pc, BitVec.add_assoc]
    · simp [step_pointer, step_move, live, pc, BitVec.add_assoc]
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  exact ⟨trace, ran.replay⟩

set_option maxRecDepth 12000 in
theorem Entry.challenge_copy_args {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 542#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs 72 5 0 3 16) s) := by
  let ops := authCopyArgs 72 5 0 3 16
  have path : ReadyPath p initial packet.size
      ([542, 547, 550].zip ops) s := by
    simp only [ops, authCopyArgs, authSource, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
    refine ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
      .empty ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simp [step_pointer, live]) rfl,
      .empty ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simp [step_pointer, step_move, live]) rfl, trivial⟩
    · simp [step_pointer, live, pc, BitVec.add_assoc]
    · simp [step_pointer, step_move, live, pc, BitVec.add_assoc]
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  exact ⟨trace, ran.replay⟩

set_option maxRecDepth 12000 in
theorem Entry.handshake_copy_args {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 645#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs 40 5 0 3 32) s) := by
  let ops := authCopyArgs 40 5 0 3 32
  have path : ReadyPath p initial packet.size
      ([645, 650, 653].zip ops) s := by
    simp only [ops, authCopyArgs, authSource, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
    refine ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
      .empty ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simp [step_pointer, live]) rfl,
      .empty ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simp [step_pointer, step_move, live]) rfl, trivial⟩
    · simp [step_pointer, live, pc, BitVec.add_assoc]
    · simp [step_pointer, step_move, live, pc, BitVec.add_assoc]
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  exact ⟨trace, ran.replay⟩

set_option maxRecDepth 12000 in
theorem Entry.signature_copy_args {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 663#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs 96 5 34 4 64) s) := by
  let ops := authCopyArgs 96 5 34 4 64
  have path : ReadyPath p initial packet.size
      ([663, 668, 672].zip ops) s := by
    simp only [ops, authCopyArgs, authSource, if_neg (by decide : 34 ≠ 0), List.zip_cons_cons, List.zip_nil_left, ReadyPath]
    refine ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
      .empty ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simp [step_pointer, live]) rfl,
      .empty ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simp [step_pointer, live]) rfl, trivial⟩
    · simp [step_pointer, live, pc, BitVec.add_assoc]
    · simp [step_pointer, live, pc, BitVec.add_assoc]
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  exact ⟨trace, ran.replay⟩

set_option maxRecDepth 12000 in
theorem Entry.key_copy_args {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 682#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs 160 8 98 4 33) s) := by
  let ops := authCopyArgs 160 8 98 4 33
  have path : ReadyPath p initial packet.size
      ([682, 690, 694].zip ops) s := by
    simp only [ops, authCopyArgs, authSource, if_neg (by decide : 98 ≠ 0), List.zip_cons_cons, List.zip_nil_left, ReadyPath]
    refine ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
      .empty ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simp [step_pointer, live]) rfl,
      .empty ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by simp [step_pointer, live]) rfl, trivial⟩
    · simp [step_pointer, live, pc, BitVec.add_assoc]
    · simp [step_pointer, live, pc, BitVec.add_assoc]
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  exact ⟨trace, ran.replay⟩

end Discv5.PacketDecode.X86_64
