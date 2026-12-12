import ImportedProofs.Discv5PacketDecode.X86_64.VersionStage

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

private def noncePath : List (Nat × Instr) :=
  [254, 259, 267, 272, 277, 281].zip setNonceArguments

set_option maxRecDepth 12000 in
private theorem Entry.nonce_path {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : ClearPrefix p initial s packet node iv) (pc : s.rip = p.wrapper + 254#64) :
    ReadyPath p initial packet.size noncePath s := by
  have live := ready.live
  let loaded := step (loadHeaderByte .rax 8) s
  let saved := step (putWord .rsp 1040 (.reg .rax) 8) loaded
  let delivered := step (putWord .r12 32 (.reg .rax) 5) saved
  have loadedPC : loaded.rip = p.wrapper + 259#64 := by
    simp [loaded, header_byte_loaded s live, pc, BitVec.add_assoc]
  have loadedLive : loaded.ms = none := by simp [loaded, header_byte_loaded s live, live]
  have savedPC : saved.rip = p.wrapper + 267#64 := by
    simp [saved, step_putRegister loaded loadedLive, loadedPC, BitVec.add_assoc]
  have savedLive : saved.ms = none := by simp [saved, step_putRegister loaded loadedLive, loadedLive]
  have deliveredPC : delivered.rip = p.wrapper + 272#64 := by
    simp [delivered, step_putRegister saved savedLive, savedPC, BitVec.add_assoc]
  have deliveredLive : delivered.ms = none := by
    simp [delivered, step_putRegister saved savedLive, savedLive]
  have loadedStack : loaded.regs.get .rsp = privateStack initial := by
    simp [loaded, header_byte_loaded s live, Regs.get_set_ne, ready.stack]
  have savedHeader : saved.regs.get .r12 = initial.regs.get .rdx := by
    simp [saved, step_putRegister loaded loadedLive, loaded, header_byte_loaded s live,
      Regs.get_set_ne, ready.header]
  simp only [noncePath, setNonceArguments, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
  refine ⟨.load_header_byte pc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) live ?_,
    .put_word loadedPC (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) loadedLive rfl ?_,
    .put_word savedPC (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) savedLive rfl ?_,
    .empty deliveredPC (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) deliveredLive rfl, ?_, ?_, trivial⟩
  · intro x hit
    rw [ready.source] at hit
    exact entry.plaintext_read (offset := 8) (by decide) hit
  · intro x hit
    change DataByte ⟨true, loaded.regs.get .rsp + 1040#64, 8⟩ x at hit
    rw [loadedStack, privateStack_base initial 1040] at hit
    exact entry.region_stack (offset := 2472) (by decide) hit
  · intro x hit
    change DataByte ⟨true, saved.regs.get .r12 + 32#64, 8⟩ x at hit
    rw [savedHeader] at hit
    exact entry.region_header (offset := 32) (by decide) hit
  · change ReadyStep p initial packet.size 277 _ (step (pointer .rdi .r12 16 5) delivered)
    apply ReadyStep.empty <;> first | decide +kernel | rfl |
      simp [step_pointer, deliveredLive, deliveredPC, BitVec.add_assoc]
  · change ReadyStep p initial packet.size 281 _
      (step (pointer .rsi .r15 9 4) (step (pointer .rdi .r12 16 5) delivered))
    apply ReadyStep.empty <;> first | decide +kernel | rfl |
      simp [step_pointer, deliveredLive, deliveredPC, BitVec.add_assoc]

def nonceEvents (p : Program) (initial : Cpu) : List Event :=
  [(p.wrapper + 254#64, loadHeaderByte .rax 8, [⟨false, plaintextBase initial + 8#64, 1⟩]),
   (p.wrapper + 259#64, putWord .rsp 1040 (.reg .rax) 8, [⟨true, privateStack initial + 1040#64, 8⟩]),
   (p.wrapper + 267#64, putWord .r12 32 (.reg .rax) 5, [⟨true, initial.regs.rdx + 32#64, 8⟩]),
   (p.wrapper + 272#64, pointer .rdi .r12 16 5, []),
   (p.wrapper + 277#64, pointer .rsi .r15 9 4, []),
   (p.wrapper + 281#64, (setCount .rdx 12), [])]

set_option maxRecDepth 12000 in
theorem Entry.nonce_replay {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : ClearPrefix p initial s packet node iv) (pc : s.rip = p.wrapper + 254#64) :
    ∃ trace : List Event, Replay p.wrapper p.calls a s trace (runLinear setNonceArguments s) ∧
      trace = nonceEvents p initial := by
  obtain ⟨trace, ran⟩ := entry.execute_path ready.images (entry.nonce_path ready pc)
  refine ⟨trace, ran.replay, ?_⟩
  have live := ready.live
  let loaded := step (loadHeaderByte .rax 8) s
  let saved := step (putWord .rsp 1040 (.reg .rax) 8) loaded
  let delivered := step (putWord .r12 32 (.reg .rax) 5) saved
  have loadedPC : loaded.rip = p.wrapper + 259#64 := by
    simp [loaded, header_byte_loaded s live, pc, BitVec.add_assoc]
  have loadedLive : loaded.ms = none := by simp [loaded, header_byte_loaded s live, live]
  have savedPC : saved.rip = p.wrapper + 267#64 := by
    simp [saved, step_putRegister loaded loadedLive, loadedPC, BitVec.add_assoc]
  have savedLive : saved.ms = none := by simp [saved, step_putRegister loaded loadedLive, loadedLive]
  have deliveredPC : delivered.rip = p.wrapper + 272#64 := by
    simp [delivered, step_putRegister saved savedLive, savedPC, BitVec.add_assoc]
  have deliveredLive : delivered.ms = none := by
    simp [delivered, step_putRegister saved savedLive, savedLive]
  have loadedStack : loaded.regs.get .rsp = privateStack initial := by
    simp [loaded, header_byte_loaded s live, Regs.get_set_ne, ready.stack]
  have savedHeader : saved.regs.get .r12 = initial.regs.get .rdx := by
    simp [saved, step_putRegister loaded loadedLive, loaded, header_byte_loaded s live,
      Regs.get_set_ne, ready.header]
  let dst := step (pointer .rdi .r12 16 5) delivered
  let src := step (pointer .rsi .r15 9 4) dst
  have dstPC : dst.rip = p.wrapper + 277#64 := by
    simp [dst, step_pointer, deliveredLive, deliveredPC, BitVec.add_assoc]
  have srcPC : src.rip = p.wrapper + 281#64 := by
    simp [src, dst, step_pointer, deliveredLive, deliveredPC, BitVec.add_assoc]
  have firstSeen : localAccesses s (loadHeaderByte .rax 8) =
      some [⟨false, plaintextBase initial + 8#64, 1⟩] := by
    simp [localAccesses, loadHeaderByte, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, ready.source]
  have savedSeen : localAccesses loaded (putWord .rsp 1040 (.reg .rax) 8) =
      some [⟨true, privateStack initial + 1040#64, 8⟩] := by
    simp [localAccesses, putWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, loadedStack]
  have deliveredSeen : localAccesses saved (putWord .r12 32 (.reg .rax) 5) =
      some [⟨true, initial.regs.rdx + 32#64, 8⟩] := by
    simp [localAccesses, putWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, savedHeader]
    rfl
  have dstSeen : localAccesses delivered (pointer .rdi .r12 16 5) = some [] := rfl
  have srcSeen : localAccesses dst (pointer .rsi .r15 9 4) = some [] := rfl
  have lenSeen : localAccesses src (setCount .rdx 12) = some [] := rfl
  rw [ran.events_eq]
  change [(s.rip, _, (localAccesses s _).getD []), (loaded.rip, _, (localAccesses loaded _).getD []),
    (saved.rip, _, (localAccesses saved _).getD []), (delivered.rip, _, (localAccesses delivered _).getD []),
    (dst.rip, _, (localAccesses dst _).getD []), (src.rip, _, (localAccesses src _).getD [])] = _
  rw [pc, loadedPC, savedPC, deliveredPC, dstPC, srcPC,
    firstSeen, savedSeen, deliveredSeen, dstSeen, srcSeen, lenSeen]
  rfl

end Discv5.PacketDecode.X86_64
