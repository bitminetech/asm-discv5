import X86.Semantics

namespace Discv5.ChallengeNew.X86_64

open X86

set_option maxRecDepth 14000

/-- Exact instruction boundaries and encodings of the linked x86-64 entry. -/
def chunks : List (List UInt8) := [
  [0x53],
  [0x55],
  [0x41, 0x54],
  [0x41, 0x55],
  [0x41, 0x56],
  [0x41, 0x57],
  [0x48, 0x83, 0xec, 0x08],
  [0x49, 0x89, 0xff],
  [0x48, 0x89, 0xf3],
  [0x4d, 0x8b, 0x67, 0x08],
  [0x4d, 0x8d, 0xaf, 0x88, 0x00, 0x00, 0x00],
  [0x48, 0x89, 0xdf],
  [0x49, 0x8d, 0x75, 0x28],
  [0xba, 0x20, 0x00, 0x00, 0x00],
  [0xe8, 0x20, 0xda, 0xff, 0xff],
  [0x48, 0x8d, 0x7b, 0x20],
  [0x49, 0x8d, 0x77, 0x20],
  [0xba, 0x20, 0x00, 0x00, 0x00],
  [0xe8, 0x0e, 0xda, 0xff, 0xff],
  [0x49, 0x8b, 0x47, 0x18],
  [0x48, 0xff, 0xc0],
  [0x48, 0x89, 0x43, 0x40],
  [0x4c, 0x89, 0xe7],
  [0x48, 0x8d, 0x73, 0x48],
  [0xba, 0x10, 0x00, 0x00, 0x00],
  [0xe8, 0x52, 0xdc, 0xff, 0xff],
  [0x48, 0x8d, 0x7b, 0x58],
  [0x48, 0x8d, 0x35, 0xc7, 0xea, 0xff, 0xff],
  [0xba, 0x06, 0x00, 0x00, 0x00],
  [0xe8, 0xdd, 0xd9, 0xff, 0xff],
  [0xc6, 0x00, 0x00],
  [0xc6, 0x40, 0x01, 0x01],
  [0xc6, 0x40, 0x02, 0x01],
  [0x48, 0x8d, 0x78, 0x03],
  [0x49, 0x8d, 0x75, 0x10],
  [0xba, 0x0c, 0x00, 0x00, 0x00],
  [0xe8, 0xc0, 0xd9, 0xff, 0xff],
  [0xc6, 0x00, 0x00],
  [0xc6, 0x40, 0x01, 0x18],
  [0x48, 0x8d, 0x68, 0x02],
  [0x4c, 0x89, 0xe7],
  [0x48, 0x89, 0xee],
  [0xba, 0x10, 0x00, 0x00, 0x00],
  [0xe8, 0x05, 0xdc, 0xff, 0xff],
  [0x4c, 0x89, 0xff],
  [0x49, 0x8d, 0x75, 0x28],
  [0xe8, 0xc9, 0xf7, 0xff, 0xff],
  [0x48, 0x85, 0xc0],
  [0x74, 0x04],
  [0x48, 0x8b, 0x40, 0x70],
  [0x48, 0x89, 0xc6],
  [0x48, 0x8d, 0x7d, 0x10],
  [0xba, 0x08, 0x00, 0x00, 0x00],
  [0xe8, 0x2f, 0xda, 0xff, 0xff],
  [0x48, 0x83, 0xc4, 0x08],
  [0x41, 0x5f],
  [0x41, 0x5e],
  [0x41, 0x5d],
  [0x41, 0x5c],
  [0x5d],
  [0x5b],
  [0xc3]]

def image : List UInt8 := chunks.flatten

def extent : Nat := 224

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 24, 31, 34, 38, 43, 48, 52, 56, 61, 66, 70, 73, 77, 80, 84, 89, 94, 98, 105, 110, 115, 118, 122, 126, 130, 134, 139, 144, 147, 151, 155, 158, 161, 166, 171, 174, 178, 183, 186, 188, 192, 195, 199, 204, 209, 213, 215, 217, 219, 221, 222, 223]

private def decode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x41 :: 0x56 :: _ => some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ => some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
  | 0x49 :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0xf3 :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩
  | 0x4d :: 0x8b :: 0x67 :: 0x08 :: _ => some ⟨.mov .q (.reg .r12) ((.mem {base := some .r15, disp := 8})), 4⟩
  | 0x4d :: 0x8d :: 0xaf :: 0x88 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.lea .q .r13 {base := some .r15, disp := 136}, 7⟩
  | 0x48 :: 0x89 :: 0xdf :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 0x49 :: 0x8d :: 0x75 :: 0x28 :: _ => some ⟨.lea .q .rsi {base := some .r13, disp := 40}, 4⟩
  | 0xba :: 0x20 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
  | 0xe8 :: 0x20 :: 0xda :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-9696)), 5⟩
  | 0x48 :: 0x8d :: 0x7b :: 0x20 :: _ => some ⟨.lea .q .rdi {base := some .rbx, disp := 32}, 4⟩
  | 0x49 :: 0x8d :: 0x77 :: 0x20 :: _ => some ⟨.lea .q .rsi {base := some .r15, disp := 32}, 4⟩
  | 0xe8 :: 0x0e :: 0xda :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-9714)), 5⟩
  | 0x49 :: 0x8b :: 0x47 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) ((.mem {base := some .r15, disp := 24})), 4⟩
  | 0x48 :: 0xff :: 0xc0 :: _ => some ⟨.un .inc .q (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0x43 :: 0x40 :: _ => some ⟨.mov .q ((.mem {base := some .rbx, disp := 64})) (.reg .rax), 4⟩
  | 0x4c :: 0x89 :: 0xe7 :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
  | 0x48 :: 0x8d :: 0x73 :: 0x48 :: _ => some ⟨.lea .q .rsi {base := some .rbx, disp := 72}, 4⟩
  | 0xba :: 0x10 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 16), 5⟩
  | 0xe8 :: 0x52 :: 0xdc :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-9134)), 5⟩
  | 0x48 :: 0x8d :: 0x7b :: 0x58 :: _ => some ⟨.lea .q .rdi {base := some .rbx, disp := 88}, 4⟩
  | 0x48 :: 0x8d :: 0x35 :: 0xc7 :: 0xea :: 0xff :: 0xff :: _ => some ⟨.lea .q .rsi {ripRel := true, disp := -5433}, 7⟩
  | 0xba :: 0x06 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 6), 5⟩
  | 0xe8 :: 0xdd :: 0xd9 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-9763)), 5⟩
  | 0xc6 :: 0x00 :: 0x00 :: _ => some ⟨.mov .b ((.mem {base := some .rax, disp := 0})) (.imm 0), 3⟩
  | 0xc6 :: 0x40 :: 0x01 :: 0x01 :: _ => some ⟨.mov .b ((.mem {base := some .rax, disp := 1})) (.imm 1), 4⟩
  | 0xc6 :: 0x40 :: 0x02 :: 0x01 :: _ => some ⟨.mov .b ((.mem {base := some .rax, disp := 2})) (.imm 1), 4⟩
  | 0x48 :: 0x8d :: 0x78 :: 0x03 :: _ => some ⟨.lea .q .rdi {base := some .rax, disp := 3}, 4⟩
  | 0x49 :: 0x8d :: 0x75 :: 0x10 :: _ => some ⟨.lea .q .rsi {base := some .r13, disp := 16}, 4⟩
  | 0xba :: 0x0c :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 12), 5⟩
  | 0xe8 :: 0xc0 :: 0xd9 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-9792)), 5⟩
  | 0xc6 :: 0x40 :: 0x01 :: 0x18 :: _ => some ⟨.mov .b ((.mem {base := some .rax, disp := 1})) (.imm 24), 4⟩
  | 0x48 :: 0x8d :: 0x68 :: 0x02 :: _ => some ⟨.lea .q .rbp {base := some .rax, disp := 2}, 4⟩
  | 0x48 :: 0x89 :: 0xee :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 0xe8 :: 0x05 :: 0xdc :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-9211)), 5⟩
  | 0x4c :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | 0xe8 :: 0xc9 :: 0xf7 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-2103)), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x74 :: 0x04 :: _ => some ⟨.jcc .e 4, 2⟩
  | 0x48 :: 0x8b :: 0x40 :: 0x70 :: _ => some ⟨.mov .q (.reg .rax) ((.mem {base := some .rax, disp := 112})), 4⟩
  | 0x48 :: 0x89 :: 0xc6 :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩
  | 0x48 :: 0x8d :: 0x7d :: 0x10 :: _ => some ⟨.lea .q .rdi {base := some .rbp, disp := 16}, 4⟩
  | 0xba :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩
  | 0xe8 :: 0x2f :: 0xda :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-9681)), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def fetchAt (n : Nat) : Option Instr := decode (image.drop n)

def imageLoaded (base : Val) (mem : Mem) : Prop :=
  ∀ j < extent, mem.read (base + BitVec.ofNat 64 j) = (image[j]?.getD default).toBitVec

/-- Instruction fetch rechecks the actual memory bytes at each native site. -/
def fetch (base : Val) (s : Cpu) : Option Instr :=
  let i := (s.rip - base).toNat
  if i ∈ offsets then
    (fetchAt i).filter fun op =>
      decide (i + op.len ≤ extent) &&
      (List.range op.len).all fun j =>
        s.mem.read (s.rip + BitVec.ofNat 64 j) == (image[i + j]?.getD default).toBitVec
  else none

theorem fetch_at {base : Val} {s : Cpu} {site : Nat} {op : Instr}
    (loaded : imageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 site)
    (listed : site ∈ offsets) (fits : site + op.len ≤ extent)
    (decoded : fetchAt site = some op) : fetch base s = some op := by
  have within : site < 2 ^ 64 := by unfold extent at fits; omega
  have localSite : (s.rip - base).toNat = site := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
  have bytesAt : ∀ j < op.len,
      s.mem.read (s.rip + BitVec.ofNat 64 j) = (image[site + j]?.getD default).toBitVec := by
    intro j near
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact loaded _ (by omega)
  simp [fetch, localSite, listed, decoded, fits]
  exact bytesAt

theorem image_extent : image.length = extent := by decide +kernel

theorem every_instruction_decodes :
    (offsets.zip chunks).all (fun (off, bytes) =>
      (fetchAt off).any (fun i => i.len = bytes.length)) = true := by decide +kernel

def copyBase (base : Val) : Val := base - 0x25b0#64
def randomBase (base : Val) : Val := base - 0x2350#64
def nodeFindBase (base : Val) : Val := base - 0x780#64
def storeBase (base : Val) : Val := base - 0x2500#64
def protocolAddress (base : Val) : Val := base - 0x14d0#64

theorem call_words :
    [43, 61, 89, 110, 139, 166, 178, 204].map fetchAt =
      [some ⟨.call (.rel (-0x25e0#64)), 5⟩, some ⟨.call (.rel (-0x25f2#64)), 5⟩,
       some ⟨.call (.rel (-0x23ae#64)), 5⟩, some ⟨.call (.rel (-0x2623#64)), 5⟩,
       some ⟨.call (.rel (-0x2640#64)), 5⟩, some ⟨.call (.rel (-0x23fb#64)), 5⟩,
       some ⟨.call (.rel (-0x837#64)), 5⟩, some ⟨.call (.rel (-0x25d1#64)), 5⟩] := by decide +kernel

theorem protocol_word :
    fetchAt 98 = some ⟨.lea .q .rsi {ripRel := true, disp := -0x1539#64}, 7⟩ := by decide +kernel

theorem relative_calls (base : Val) :
    base + 48#64 - 0x25e0#64 = copyBase base ∧
    base + 66#64 - 0x25f2#64 = copyBase base ∧
    base + 94#64 - 0x23ae#64 = randomBase base ∧
    base + 115#64 - 0x2623#64 = copyBase base ∧
    base + 144#64 - 0x2640#64 = copyBase base ∧
    base + 171#64 - 0x23fb#64 = randomBase base ∧
    base + 183#64 - 0x837#64 = nodeFindBase base ∧
    base + 209#64 - 0x25d1#64 = storeBase base ∧
    base + 105#64 - 0x1539#64 = protocolAddress base := by
  unfold copyBase randomBase nodeFindBase storeBase protocolAddress
  repeat' constructor <;> bv_omega

end Discv5.ChallengeNew.X86_64
