import ImportedProofs.Discv5PacketDecode.X86_64.AuthDispatch

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (localAccesses)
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

def authCopyArgEvents (p : Program) (site dst dw src sw n : Nat) : List Event :=
  [(p.wrapper + BitVec.ofNat 64 site, pointer .rdi .r12 (BitVec.ofNat 64 dst) dw, []),
   (p.wrapper + BitVec.ofNat 64 (site + dw), authSource src sw, []),
   (p.wrapper + BitVec.ofNat 64 (site + dw + sw), setCount .rdx (BitVec.ofNat 64 n), [])]

private theorem Linear.auth_copy_events {p : Program} {a : Authority} {s out : Cpu}
    {trace : List Event} {site dst dw src sw n : Nat}
    (ran : Linear p a (authCopyArgs dst dw src sw (BitVec.ofNat 64 n)) s trace out)
    (pc : s.rip = p.wrapper + BitVec.ofNat 64 site) (live : s.ms = none)
    (width : src = 0 → sw = 3) : trace = authCopyArgEvents p site dst dw src sw n := by
  let first := pointer .rdi .r12 (BitVec.ofNat 64 dst) dw
  let second := authSource src sw
  let third := setCount .rdx (BitVec.ofNat 64 n)
  let afterDst := step first s
  let afterSrc := step second afterDst
  have dstPC : afterDst.rip = p.wrapper + BitVec.ofNat 64 (site + dw) := by
    simp [afterDst, first, step_pointer s live, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have dstLive : afterDst.ms = none := by simp [afterDst, first, step_pointer s live, live]
  have srcPC : afterSrc.rip = p.wrapper + BitVec.ofNat 64 (site + dw + sw) := by
    by_cases zero : src = 0
    · have len := width zero
      simp [afterSrc, second, authSource, zero, len, step_move afterDst dstLive,
        dstPC, BitVec.ofNat_add, BitVec.add_assoc]
    · simp [afterSrc, second, authSource, zero, step_pointer afterDst dstLive,
        dstPC, BitVec.ofNat_add, BitVec.add_assoc]
  have firstSeen : localAccesses s first = some [] := rfl
  have secondSeen : localAccesses afterDst second = some [] := by
    by_cases zero : src = 0
    · simp only [second, authSource, if_pos zero]
      rfl
    · simp only [second, authSource, if_neg zero]
      rfl
  have thirdSeen : localAccesses afterSrc third = some [] := rfl
  rw [ran.events_eq]
  change [(s.rip, first, (localAccesses s first).getD []),
    (afterDst.rip, second, (localAccesses afterDst second).getD []),
    (afterSrc.rip, third, (localAccesses afterSrc third).getD [])] = _
  rw [pc, dstPC, srcPC, firstSeen, secondSeen, thirdSeen]
  rfl

set_option maxRecDepth 12000 in
theorem Entry.message_copy_args {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 503#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs 40 5 0 3 32) s) ∧
      trace = authCopyArgEvents p 503 40 5 0 3 32 := by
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
  exact ⟨trace, ran.replay, Linear.auth_copy_events (site := 503) (dst := 40)
    (dw := 5) (src := 0) (sw := 3) (n := 32) ran pc live (by decide)⟩

set_option maxRecDepth 12000 in
theorem Entry.challenge_copy_args {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 542#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs 72 5 0 3 16) s) ∧
      trace = authCopyArgEvents p 542 72 5 0 3 16 := by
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
  exact ⟨trace, ran.replay, Linear.auth_copy_events (site := 542) (dst := 72)
    (dw := 5) (src := 0) (sw := 3) (n := 16) ran pc live (by decide)⟩

set_option maxRecDepth 12000 in
theorem Entry.handshake_copy_args {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 645#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs 40 5 0 3 32) s) ∧
      trace = authCopyArgEvents p 645 40 5 0 3 32 := by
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
  exact ⟨trace, ran.replay, Linear.auth_copy_events (site := 645) (dst := 40)
    (dw := 5) (src := 0) (sw := 3) (n := 32) ran pc live (by decide)⟩

set_option maxRecDepth 12000 in
theorem Entry.signature_copy_args {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 663#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs 96 5 34 4 64) s) ∧
      trace = authCopyArgEvents p 663 96 5 34 4 64 := by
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
  exact ⟨trace, ran.replay, Linear.auth_copy_events (site := 663) (dst := 96)
    (dw := 5) (src := 34) (sw := 4) (n := 64) ran pc live (by decide)⟩

set_option maxRecDepth 12000 in
theorem Entry.key_copy_args {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 682#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs 160 8 98 4 33) s) ∧
      trace = authCopyArgEvents p 682 160 8 98 4 33 := by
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
  exact ⟨trace, ran.replay, Linear.auth_copy_events (site := 682) (dst := 160)
    (dw := 8) (src := 98) (sw := 4) (n := 33) ran pc live (by decide)⟩

end Discv5.PacketDecode.X86_64
