import ImportedProofs.Discv5OnHandshake.X86_64Cells

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def workTrace (base : Address) : List Access := [event base 7]

def workState (base : Address) (s : Cpu) :=
  let t8 := movePC s .r15 s.regs.rdi (sitePC base 8)
  t8

theorem work_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 7 s) :
    Replay initial.rip (continuation initial) s (workTrace initial.rip) (workState initial.rip s) ∧
      Cursor initial 8 (workState initial.rip s) := by
  obtain ⟨r7,c8⟩ := cur.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  exact ⟨r7,c8⟩

def probeArgsTrace (base : Address) : List Access := [event base 9, event base 10, event base 11, event base 12]

def probeArgsState (base : Address) (s : Cpu) :=
  let t10 := movePC s .r13 (s.regs.r15 + 176) (sitePC base 10)
  let t11 := movePC t10 .rsi t10.regs.r13 (sitePC base 11)
  let t12 := movePC t11 .rdx (t11.regs.r15 + 32) (sitePC base 12)
  let t13 := Discv5.ChallengeFind.X86_64.zeroRegister t12 .rcx (sitePC base 13)
  t13

theorem probeArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 9 s) :
    Replay initial.rip (continuation initial) s (probeArgsTrace initial.rip) (probeArgsState initial.rip s) ∧
      Cursor initial 13 (probeArgsState initial.rip s) := by
  let t10 := movePC s .r13 (s.regs.r15 + 176) (sitePC initial.rip 10)
  let t11 := movePC t10 .rsi t10.regs.r13 (sitePC initial.rip 11)
  let t12 := movePC t11 .rdx (t11.regs.r15 + 32) (sitePC initial.rip 12)
  obtain ⟨r9,c10⟩ := cur.leaAt (j := 10) entry .r13 .r15 176 7 rfl rfl
  obtain ⟨r10,c11⟩ := c10.moveAt (j := 11) entry .rsi .r13 3 rfl rfl
  obtain ⟨r11,c12⟩ := c11.leaAt (j := 12) entry .rdx .r15 32 4 rfl rfl
  obtain ⟨r12,c13⟩ := c12.zeroAt (j := 13) entry .rcx 2 rfl rfl
  exact ⟨r9.append (r10.append (r11.append (r12))),c13⟩

def keepSlotTrace (base : Address) : List Access := [event base 16, event base 17]

def keepSlotState (base : Address) (s : Cpu) :=
  let t17 := movePC s .rbx s.regs.rax (sitePC base 17)
  let t18 := Discv5.ChallengeFind.X86_64.zeroRegister t17 .r14 (sitePC base 18)
  t18

theorem keepSlot_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 16 s) :
    Replay initial.rip (continuation initial) s (keepSlotTrace initial.rip) (keepSlotState initial.rip s) ∧
      Cursor initial 18 (keepSlotState initial.rip s) := by
  let t17 := movePC s .rbx s.regs.rax (sitePC initial.rip 17)
  obtain ⟨r16,c17⟩ := cur.moveAt (j := 17) entry .rbx .rax 3 rfl rfl
  obtain ⟨r17,c18⟩ := c17.zeroAt (j := 18) entry .r14 3 rfl rfl
  exact ⟨r16.append (r17),c18⟩

def reserveTrace (base : Address) : List Access := [event base 20]

def reserveState (base : Address) (s : Cpu) :=
  let t21 := movePC s .rsi (s.regs.r15 + 13536) (sitePC base 21)
  t21

theorem reserve_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 20 s) :
    Replay initial.rip (continuation initial) s (reserveTrace initial.rip) (reserveState initial.rip s) ∧
      Cursor initial 21 (reserveState initial.rip s) := by
  obtain ⟨r20,c21⟩ := cur.leaAt (j := 21) entry .rsi .r15 13536 7 rfl rfl
  exact ⟨r20,c21⟩

def decodeArgsTrace (base : Address) : List Access := [event base 22, event base 23]

def decodeArgsState (base : Address) (s : Cpu) :=
  let t23 := movePC s .rdi (s.regs.r15 + 336) (sitePC base 23)
  let t24 := movePC t23 .rdx (t23.regs.r15 + 2264) (sitePC base 24)
  t24

theorem decodeArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 22 s) :
    Replay initial.rip (continuation initial) s (decodeArgsTrace initial.rip) (decodeArgsState initial.rip s) ∧
      Cursor initial 24 (decodeArgsState initial.rip s) := by
  let t23 := movePC s .rdi (s.regs.r15 + 336) (sitePC initial.rip 23)
  obtain ⟨r22,c23⟩ := cur.leaAt (j := 23) entry .rdi .r15 336 7 rfl rfl
  obtain ⟨r23,c24⟩ := c23.leaAt (j := 24) entry .rdx .r15 2264 7 rfl rfl
  exact ⟨r22.append (r23),c24⟩

def equalArgsTrace (base : Address) : List Access := [event base 27, event base 28, event base 29]

def equalArgsState (base : Address) (s : Cpu) :=
  let t28 := movePC s .rdi (s.regs.r15 + 2264) (sitePC base 28)
  let t29 := movePC t28 .rsi t28.regs.r13 (sitePC base 29)
  let t30 := movePC t29 .rdx (Value.trunc .d 32) (sitePC base 30)
  t30

theorem equalArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 27 s) :
    Replay initial.rip (continuation initial) s (equalArgsTrace initial.rip) (equalArgsState initial.rip s) ∧
      Cursor initial 30 (equalArgsState initial.rip s) := by
  let t28 := movePC s .rdi (s.regs.r15 + 2264) (sitePC initial.rip 28)
  let t29 := movePC t28 .rsi t28.regs.r13 (sitePC initial.rip 29)
  obtain ⟨r27,c28⟩ := cur.leaAt (j := 28) entry .rdi .r15 2264 7 rfl rfl
  obtain ⟨r28,c29⟩ := c28.moveAt (j := 29) entry .rsi .r13 3 rfl rfl
  obtain ⟨r29,c30⟩ := c29.immAt (j := 30) entry .rdx 32 5 rfl rfl
  exact ⟨r27.append (r28.append (r29)),c30⟩

def fromRecordTrace (base : Address) : List Access := [event base 33, event base 34]

def fromRecordState (base : Address) (s : Cpu) :=
  let t34 := movePC s .rbp (s.regs.r15 + 2296) (sitePC base 34)
  let t35 := movePC t34 .r14 (Value.trunc .d 1) (sitePC base 35)
  t35

theorem fromRecord_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 33 s) :
    Replay initial.rip (continuation initial) s (fromRecordTrace initial.rip) (fromRecordState initial.rip s) ∧
      Cursor initial 35 (fromRecordState initial.rip s) := by
  let t34 := movePC s .rbp (s.regs.r15 + 2296) (sitePC initial.rip 34)
  obtain ⟨r33,c34⟩ := cur.leaAt (j := 34) entry .rbp .r15 2296 7 rfl rfl
  obtain ⟨r34,c35⟩ := c34.immAt (j := 35) entry .r14 1 6 rfl rfl
  exact ⟨r33.append (r34),c35⟩

def nodeArgsTrace (base : Address) : List Access := [event base 36, event base 37]

def nodeArgsState (base : Address) (s : Cpu) :=
  let t37 := movePC s .rdi s.regs.r15 (sitePC base 37)
  let t38 := movePC t37 .rsi t37.regs.r13 (sitePC base 38)
  t38

theorem nodeArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 36 s) :
    Replay initial.rip (continuation initial) s (nodeArgsTrace initial.rip) (nodeArgsState initial.rip s) ∧
      Cursor initial 38 (nodeArgsState initial.rip s) := by
  let t37 := movePC s .rdi s.regs.r15 (sitePC initial.rip 37)
  obtain ⟨r36,c37⟩ := cur.moveAt (j := 37) entry .rdi .r15 3 rfl rfl
  obtain ⟨r37,c38⟩ := c37.moveAt (j := 38) entry .rsi .r13 3 rfl rfl
  exact ⟨r36.append (r37),c38⟩

def fromCacheTrace (base : Address) : List Access := [event base 41]

def fromCacheState (base : Address) (s : Cpu) :=
  let t42 := movePC s .rbp (s.regs.rax + 32) (sitePC base 42)
  t42

theorem fromCache_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s) :
    Replay initial.rip (continuation initial) s (fromCacheTrace initial.rip) (fromCacheState initial.rip s) ∧
      Cursor initial 42 (fromCacheState initial.rip s) := by
  obtain ⟨r41,c42⟩ := cur.leaAt (j := 42) entry .rbp .rax 32 4 rfl rfl
  exact ⟨r41,c42⟩

def verifyArgsTrace (base : Address) : List Access := [event base 42, event base 43, event base 44, event base 45, event base 46]

def verifyArgsState (base : Address) (s : Cpu) :=
  let t43 := movePC s .rdi s.regs.rbp (sitePC base 43)
  let t44 := movePC t43 .rsi (t43.regs.rbx + 72) (sitePC base 44)
  let t45 := movePC t44 .rdx (t44.regs.r15 + 136) (sitePC base 45)
  let t46 := movePC t45 .rcx (t45.regs.r12 + 72) (sitePC base 46)
  let t47 := movePC t46 .r8 (t46.regs.r15 + 11016) (sitePC base 47)
  t47

theorem verifyArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 42 s) :
    Replay initial.rip (continuation initial) s (verifyArgsTrace initial.rip) (verifyArgsState initial.rip s) ∧
      Cursor initial 47 (verifyArgsState initial.rip s) := by
  let t43 := movePC s .rdi s.regs.rbp (sitePC initial.rip 43)
  let t44 := movePC t43 .rsi (t43.regs.rbx + 72) (sitePC initial.rip 44)
  let t45 := movePC t44 .rdx (t44.regs.r15 + 136) (sitePC initial.rip 45)
  let t46 := movePC t45 .rcx (t45.regs.r12 + 72) (sitePC initial.rip 46)
  obtain ⟨r42,c43⟩ := cur.moveAt (j := 43) entry .rdi .rbp 3 rfl rfl
  obtain ⟨r43,c44⟩ := c43.leaAt (j := 44) entry .rsi .rbx 72 4 rfl rfl
  obtain ⟨r44,c45⟩ := c44.leaAt (j := 45) entry .rdx .r15 136 7 rfl rfl
  obtain ⟨r45,c46⟩ := c45.leaAt (j := 46) entry .rcx .r12 72 5 rfl rfl
  obtain ⟨r46,c47⟩ := c46.leaAt (j := 47) entry .r8 .r15 11016 7 rfl rfl
  exact ⟨r42.append (r43.append (r44.append (r45.append (r46)))),c47⟩

def senderArgsTrace (base : Address) : List Access := [event base 52, event base 53, event base 54]

def senderArgsState (base : Address) (s : Cpu) :=
  let t53 := movePC s .rdi (s.regs.r15 + 11024) (sitePC base 53)
  let t54 := movePC t53 .rsi t53.regs.r13 (sitePC base 54)
  let t55 := movePC t54 .rdx (Value.trunc .d 32) (sitePC base 55)
  t55

theorem senderArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 52 s) :
    Replay initial.rip (continuation initial) s (senderArgsTrace initial.rip) (senderArgsState initial.rip s) ∧
      Cursor initial 55 (senderArgsState initial.rip s) := by
  let t53 := movePC s .rdi (s.regs.r15 + 11024) (sitePC initial.rip 53)
  let t54 := movePC t53 .rsi t53.regs.r13 (sitePC initial.rip 54)
  obtain ⟨r52,c53⟩ := cur.leaAt (j := 53) entry .rdi .r15 11024 7 rfl rfl
  obtain ⟨r53,c54⟩ := c53.moveAt (j := 54) entry .rsi .r13 3 rfl rfl
  obtain ⟨r54,c55⟩ := c54.immAt (j := 55) entry .rdx 32 5 rfl rfl
  exact ⟨r52.append (r53.append (r54)),c55⟩

def recipientArgsTrace (base : Address) : List Access := [event base 56, event base 57, event base 58]

def recipientArgsState (base : Address) (s : Cpu) :=
  let t57 := movePC s .rdi s.regs.rax (sitePC base 57)
  let t58 := movePC t57 .rsi (t57.regs.r12 + 72) (sitePC base 58)
  let t59 := movePC t58 .rdx (Value.trunc .d 32) (sitePC base 59)
  t59

theorem recipientArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 56 s) :
    Replay initial.rip (continuation initial) s (recipientArgsTrace initial.rip) (recipientArgsState initial.rip s) ∧
      Cursor initial 59 (recipientArgsState initial.rip s) := by
  let t57 := movePC s .rdi s.regs.rax (sitePC initial.rip 57)
  let t58 := movePC t57 .rsi (t57.regs.r12 + 72) (sitePC initial.rip 58)
  obtain ⟨r56,c57⟩ := cur.moveAt (j := 57) entry .rdi .rax 3 rfl rfl
  obtain ⟨r57,c58⟩ := c57.leaAt (j := 58) entry .rsi .r12 72 5 rfl rfl
  obtain ⟨r58,c59⟩ := c58.immAt (j := 59) entry .rdx 32 5 rfl rfl
  exact ⟨r56.append (r57.append (r58)),c59⟩

def deriveArgsTrace (base : Address) : List Access := [event base 60, event base 61, event base 62, event base 63, event base 64]

def deriveArgsState (base : Address) (s : Cpu) :=
  let t61 := movePC s .rdi (s.regs.r12 + 0) (sitePC base 61)
  let t62 := movePC t61 .rsi (t61.regs.r15 + 296) (sitePC base 62)
  let t63 := movePC t62 .rdx (t62.regs.rbx + 72) (sitePC base 63)
  let t64 := movePC t63 .rcx (t63.regs.r15 + 11024) (sitePC base 64)
  let t65 := movePC t64 .r8 (t64.regs.r15 + 13064) (sitePC base 65)
  t65

theorem deriveArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 60 s) :
    Replay initial.rip (continuation initial) s (deriveArgsTrace initial.rip) (deriveArgsState initial.rip s) ∧
      Cursor initial 65 (deriveArgsState initial.rip s) := by
  let t61 := movePC s .rdi (s.regs.r12 + 0) (sitePC initial.rip 61)
  let t62 := movePC t61 .rsi (t61.regs.r15 + 296) (sitePC initial.rip 62)
  let t63 := movePC t62 .rdx (t62.regs.rbx + 72) (sitePC initial.rip 63)
  let t64 := movePC t63 .rcx (t63.regs.r15 + 11024) (sitePC initial.rip 64)
  obtain ⟨r60,c61⟩ := cur.leaAt (j := 61) entry .rdi .r12 0 4 rfl rfl
  obtain ⟨r61,c62⟩ := c61.leaAt (j := 62) entry .rsi .r15 296 7 rfl rfl
  obtain ⟨r62,c63⟩ := c62.leaAt (j := 63) entry .rdx .rbx 72 4 rfl rfl
  obtain ⟨r63,c64⟩ := c63.leaAt (j := 64) entry .rcx .r15 11024 7 rfl rfl
  obtain ⟨r64,c65⟩ := c64.leaAt (j := 65) entry .r8 .r15 13064 7 rfl rfl
  exact ⟨r60.append (r61.append (r62.append (r63.append (r64)))),c65⟩

def openArgsTrace (base : Address) : List Access := [event base 68, event base 69, event base 70, event base 71]

def openArgsState (base : Address) (s : Cpu) :=
  let t69 := movePC s .rdi (s.regs.r15 + 136) (sitePC base 69)
  let t70 := movePC t69 .rsi (t69.regs.r15 + 13064) (sitePC base 70)
  let t71 := movePC t70 .rdx (t70.regs.r15 + 8080) (sitePC base 71)
  let t72 := movePC t71 .rcx (t71.regs.r15 + 5472) (sitePC base 72)
  t72

theorem openArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 68 s) :
    Replay initial.rip (continuation initial) s (openArgsTrace initial.rip) (openArgsState initial.rip s) ∧
      Cursor initial 72 (openArgsState initial.rip s) := by
  let t69 := movePC s .rdi (s.regs.r15 + 136) (sitePC initial.rip 69)
  let t70 := movePC t69 .rsi (t69.regs.r15 + 13064) (sitePC initial.rip 70)
  let t71 := movePC t70 .rdx (t70.regs.r15 + 8080) (sitePC initial.rip 71)
  obtain ⟨r68,c69⟩ := cur.leaAt (j := 69) entry .rdi .r15 136 7 rfl rfl
  obtain ⟨r69,c70⟩ := c69.leaAt (j := 70) entry .rsi .r15 13064 7 rfl rfl
  obtain ⟨r70,c71⟩ := c70.leaAt (j := 71) entry .rdx .r15 8080 7 rfl rfl
  obtain ⟨r71,c72⟩ := c71.leaAt (j := 72) entry .rcx .r15 5472 7 rfl rfl
  exact ⟨r68.append (r69.append (r70.append (r71))),c72⟩

def putArgsTrace (base : Address) : List Access := [event base 75, event base 76, event base 77, event base 78, event base 79]

def putArgsState (base : Address) (s : Cpu) :=
  let t76 := movePC s .rdi s.regs.r15 (sitePC base 76)
  let t77 := movePC t76 .rsi t76.regs.r13 (sitePC base 77)
  let t78 := movePC t77 .rdx (t77.regs.r15 + 32) (sitePC base 78)
  let t79 := movePC t78 .rcx (t78.regs.r15 + 13080) (sitePC base 79)
  let t80 := movePC t79 .r8 (t79.regs.r15 + 13064) (sitePC base 80)
  t80

theorem putArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 75 s) :
    Replay initial.rip (continuation initial) s (putArgsTrace initial.rip) (putArgsState initial.rip s) ∧
      Cursor initial 80 (putArgsState initial.rip s) := by
  let t76 := movePC s .rdi s.regs.r15 (sitePC initial.rip 76)
  let t77 := movePC t76 .rsi t76.regs.r13 (sitePC initial.rip 77)
  let t78 := movePC t77 .rdx (t77.regs.r15 + 32) (sitePC initial.rip 78)
  let t79 := movePC t78 .rcx (t78.regs.r15 + 13080) (sitePC initial.rip 79)
  obtain ⟨r75,c76⟩ := cur.moveAt (j := 76) entry .rdi .r15 3 rfl rfl
  obtain ⟨r76,c77⟩ := c76.moveAt (j := 77) entry .rsi .r13 3 rfl rfl
  obtain ⟨r77,c78⟩ := c77.leaAt (j := 78) entry .rdx .r15 32 4 rfl rfl
  obtain ⟨r78,c79⟩ := c78.leaAt (j := 79) entry .rcx .r15 13080 7 rfl rfl
  obtain ⟨r79,c80⟩ := c79.leaAt (j := 80) entry .r8 .r15 13064 7 rfl rfl
  exact ⟨r75.append (r76.append (r77.append (r78.append (r79)))),c80⟩

def addArgsTrace (base : Address) : List Access := [event base 84, event base 85, event base 86]

def addArgsState (base : Address) (s : Cpu) :=
  let t85 := movePC s .rdi s.regs.r15 (sitePC base 85)
  let t86 := movePC t85 .rsi (t85.regs.r15 + 2264) (sitePC base 86)
  let t87 := movePC t86 .rdx (t86.regs.r15 + 336) (sitePC base 87)
  t87

theorem addArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 84 s) :
    Replay initial.rip (continuation initial) s (addArgsTrace initial.rip) (addArgsState initial.rip s) ∧
      Cursor initial 87 (addArgsState initial.rip s) := by
  let t85 := movePC s .rdi s.regs.r15 (sitePC initial.rip 85)
  let t86 := movePC t85 .rsi (t85.regs.r15 + 2264) (sitePC initial.rip 86)
  obtain ⟨r84,c85⟩ := cur.moveAt (j := 85) entry .rdi .r15 3 rfl rfl
  obtain ⟨r85,c86⟩ := c85.leaAt (j := 86) entry .rsi .r15 2264 7 rfl rfl
  obtain ⟨r86,c87⟩ := c86.leaAt (j := 87) entry .rdx .r15 336 7 rfl rfl
  exact ⟨r84.append (r85.append (r86)),c87⟩

def dispatchArgsTrace (base : Address) : List Access := [event base 88]

def dispatchArgsState (base : Address) (s : Cpu) :=
  let t89 := movePC s .rdi s.regs.r15 (sitePC base 89)
  t89

theorem dispatchArgs_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 88 s) :
    Replay initial.rip (continuation initial) s (dispatchArgsTrace initial.rip) (dispatchArgsState initial.rip s) ∧
      Cursor initial 89 (dispatchArgsState initial.rip s) := by
  obtain ⟨r88,c89⟩ := cur.moveAt (j := 89) entry .rdi .r15 3 rfl rfl
  exact ⟨r88,c89⟩

end Discv5.OnHandshake.X86_64
