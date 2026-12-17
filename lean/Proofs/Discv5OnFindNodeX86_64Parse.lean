import Proofs.Discv5OnFindNodeX86_64Arithmetic
namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (zeroRegister increment)

def listOriginTrace (base addr : Address) : List Access := [event base 14,
  readEvent base 15 addr 8]

def listOriginState (base word : Address) (s : Cpu) :=
  let t15 := movePC s .r14 (s.regs.r15 + 23776) (sitePC base 15)
  let t16 := addRegister t15 .r14 word (sitePC base 16)
  t16

theorem listOrigin_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 14 s)
    (location : (s.regs.r15 + 23776#64) + 8#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (listOriginTrace initial.rip addr) (listOriginState initial.rip word s) ∧
      Cursor initial 16 (listOriginState initial.rip word s) := by
  let t15 := movePC s .r14 (s.regs.r15 + 23776) (sitePC initial.rip 15)
  obtain ⟨r14,c15⟩ := cur.leaAt (j := 15) entry .r14 .r15 23776 7 rfl rfl
  change Cursor initial 15 t15 at c15
  have found : t15.regs.get .r14 + (8 : Address) = addr := location
  have wordAt : t15.mem.readSize .q addr = word := value
  have path := c15.readWord (j := 16) entry .r14 .r14 8 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r15,c16⟩ := path
  exact ⟨r14.append (r15),c16⟩

def listBoundsTrace (base addr : Address) : List Access := [event base 16,
  event base 17,
  event base 18,
  readEvent base 19 addr 8,
  event base 20,
  event base 21,
  event base 22]

def listBoundsState (base word : Address) (s : Cpu) :=
  let t17 := movePC s .rbx (s.regs.rax) (sitePC base 17)
  let t18 := subtractRegister t17 .rbx (t17.regs.r14) (sitePC base 18)
  let t19 := shifted t18 .rbx .shr (t18.regs.rbx >>> 5) (sitePC base 19)
  let t20 := movePC t19 .rbp word (sitePC base 20)
  let t21 := addRegister t20 .rbp (t20.regs.rbx) (sitePC base 21)
  let t22 := increment t21 .rbx (sitePC base 22)
  let t23 := zeroRegister t22 .r12 (sitePC base 23)
  t23

theorem listBounds_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 16 s)
    (location : s.regs.rax + 24#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (listBoundsTrace initial.rip addr) (listBoundsState initial.rip word s) ∧
      Cursor initial 23 (listBoundsState initial.rip word s) := by
  let t17 := movePC s .rbx (s.regs.rax) (sitePC initial.rip 17)
  let t18 := subtractRegister t17 .rbx (t17.regs.r14) (sitePC initial.rip 18)
  let t19 := shifted t18 .rbx .shr (t18.regs.rbx >>> 5) (sitePC initial.rip 19)
  let t20 := movePC t19 .rbp word (sitePC initial.rip 20)
  let t21 := addRegister t20 .rbp (t20.regs.rbx) (sitePC initial.rip 21)
  let t22 := increment t21 .rbx (sitePC initial.rip 22)
  obtain ⟨r16,c17⟩ := cur.moveAt (j := 17) entry .rbx .rax 3 rfl rfl
  obtain ⟨r17,c18⟩ := c17.subWord (j := 18) entry .rbx .r14 3 rfl rfl
  obtain ⟨r18,c19⟩ := c18.shrWord (j := 19) entry .rbx 4 rfl rfl
  change Cursor initial 19 t19 at c19
  have found : t19.regs.get .rax + (24 : Address) = addr := location
  have wordAt : t19.mem.readSize .q addr = word := value
  have path := c19.loadAt (j := 20) entry .rbp .rax 24 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r19,c20⟩ := path
  obtain ⟨r20,c21⟩ := c20.addWord (j := 21) entry .rbp .rbx 3 rfl rfl
  obtain ⟨r21,c22⟩ := c21.incAt (j := 22) entry .rbx 3 rfl rfl
  obtain ⟨r22,c23⟩ := c22.zeroAt (j := 23) entry .r12 3 rfl rfl
  exact ⟨r16.append (r17.append (r18.append (r19.append (r20.append (r21.append (r22)))))),c23⟩

def itemAddressTrace (base addr : Address) : List Access := [event base 25,
  event base 26,
  event base 27,
  readEvent base 28 addr 8]

def itemAddressState (base word : Address) (s : Cpu) :=
  let t26 := movePC s .rsi (s.regs.rbx) (sitePC base 26)
  let t27 := shifted t26 .rsi .shl (t26.regs.rsi <<< 5) (sitePC base 27)
  let t28 := addRegister t27 .rsi (t27.regs.r14) (sitePC base 28)
  let t29 := addRegister t28 .rbx word (sitePC base 29)
  t29

theorem itemAddress_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s)
    (location : ((s.regs.rbx <<< 5) + s.regs.r14) + 24#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (itemAddressTrace initial.rip addr) (itemAddressState initial.rip word s) ∧
      Cursor initial 29 (itemAddressState initial.rip word s) := by
  let t26 := movePC s .rsi (s.regs.rbx) (sitePC initial.rip 26)
  let t27 := shifted t26 .rsi .shl (t26.regs.rsi <<< 5) (sitePC initial.rip 27)
  let t28 := addRegister t27 .rsi (t27.regs.r14) (sitePC initial.rip 28)
  obtain ⟨r25,c26⟩ := cur.moveAt (j := 26) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r26,c27⟩ := c26.shlWord (j := 27) entry .rsi 4 rfl rfl
  obtain ⟨r27,c28⟩ := c27.addWord (j := 28) entry .rsi .r14 3 rfl rfl
  change Cursor initial 28 t28 at c28
  have found : t28.regs.get .rsi + (24 : Address) = addr := location
  have wordAt : t28.mem.readSize .q addr = word := value
  have path := c28.readWord (j := 29) entry .rbx .rsi 24 4 rfl rfl
  dsimp only at path
  rw [found,wordAt] at path
  obtain ⟨r28,c29⟩ := path
  exact ⟨r25.append (r26.append (r27.append (r28))),c29⟩

end Discv5.OnFindNode.X86_64
