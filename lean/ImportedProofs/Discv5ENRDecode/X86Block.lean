import ImportedProofs.Discv5ENRDecode.X86Replay

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

/-- Straight-line paths ending at the next branch, call, non-scalar
    instruction, control-flow join or the common return. -/
inductive Block where
  | at0
  | at28
  | at42
  | at55
  | at68
  | at80
  | at109
  | at118
  | at150
  | at161
  | at175
  | at186
  | at202
  | at216
  | at237
  | at242
  | at256
  | at295
  | at305
  | at312
  | at325
  | at346
  | at353
  | at358
  | at363
  | at368
  | at377
  | at391
  | at397
  | at402
  | at430
  | at448
  | at455
  | at497
  | at512
  | at523
  | at542
  | at569
  | at575
  | at589
  | at600
  | at611
  | at622
  | at632
  | at651
  | at660
  | at667
  | at675
  | at685
  | at690
  | at700
  | at711
  | at727
  | at737
  | at747
  | at772
  | at778
  | at786
  | at792
  | at797
  | at803
  | at814
  | at827
  | at833
  | at842
  | at852
  | at862
  | at880
  | at886
  | at902
  | at917
  | at929
  | at959
  | at968
  | at994
  | at1020
  | at1066
  | at1084
  | at1111
  | at1139
  | at1144
  | at1154
  | at1158
  | at1163

def Block.pc : Block → Nat
  | .at0 => 0
  | .at28 => 28
  | .at42 => 42
  | .at55 => 55
  | .at68 => 68
  | .at80 => 80
  | .at109 => 109
  | .at118 => 118
  | .at150 => 150
  | .at161 => 161
  | .at175 => 175
  | .at186 => 186
  | .at202 => 202
  | .at216 => 216
  | .at237 => 237
  | .at242 => 242
  | .at256 => 256
  | .at295 => 295
  | .at305 => 305
  | .at312 => 312
  | .at325 => 325
  | .at346 => 346
  | .at353 => 353
  | .at358 => 358
  | .at363 => 363
  | .at368 => 368
  | .at377 => 377
  | .at391 => 391
  | .at397 => 397
  | .at402 => 402
  | .at430 => 430
  | .at448 => 448
  | .at455 => 455
  | .at497 => 497
  | .at512 => 512
  | .at523 => 523
  | .at542 => 542
  | .at569 => 569
  | .at575 => 575
  | .at589 => 589
  | .at600 => 600
  | .at611 => 611
  | .at622 => 622
  | .at632 => 632
  | .at651 => 651
  | .at660 => 660
  | .at667 => 667
  | .at675 => 675
  | .at685 => 685
  | .at690 => 690
  | .at700 => 700
  | .at711 => 711
  | .at727 => 727
  | .at737 => 737
  | .at747 => 747
  | .at772 => 772
  | .at778 => 778
  | .at786 => 786
  | .at792 => 792
  | .at797 => 797
  | .at803 => 803
  | .at814 => 814
  | .at827 => 827
  | .at833 => 833
  | .at842 => 842
  | .at852 => 852
  | .at862 => 862
  | .at880 => 880
  | .at886 => 886
  | .at902 => 902
  | .at917 => 917
  | .at929 => 929
  | .at959 => 959
  | .at968 => 968
  | .at994 => 994
  | .at1020 => 1020
  | .at1066 => 1066
  | .at1084 => 1084
  | .at1111 => 1111
  | .at1139 => 1139
  | .at1144 => 1144
  | .at1154 => 1154
  | .at1158 => 1158
  | .at1163 => 1163

def Block.ops : Block → List Instr
  | .at0 => entry
  | .at28 =>
    [⟨.bin .cmp .q (.mem { base := some .rbp }) (.imm 0x2800), 8⟩,
     ⟨.jcc .b 0x461, 6⟩]
  | .at42 =>
    [⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩,
     ⟨.mov .d (.reg .rsi) (.imm 0xc88), 5⟩]
  | .at55 =>
    [⟨.mov .q (.reg .rax) (.mem { base := some .rbx, disp := 0x10 }), 4⟩,
     ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
     ⟨.jcc .e 0x442, 6⟩]
  | .at68 =>
    [⟨.bin .cmp .q (.reg .rax) (.imm 0x12c), 6⟩,
     ⟨.jcc .a 0x436, 6⟩]
  | .at80 =>
    [⟨.mov .q (.reg .r13) (.mem { base := some .rbx, disp := 0x8 }), 4⟩,
     ⟨.bin .add .q (.reg .r13) (.reg .rbx), 3⟩,
     ⟨.lea .q .rsi { base := some .rbp, disp := 0x1e0 }, 7⟩,
     ⟨.mov .q (.mem { base := some .rsi }) (.imm 0x2598), 7⟩,
     ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩]
  | .at109 =>
    [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
     ⟨.jcc .ne 0x410, 6⟩]
  | .at118 =>
    [⟨.lea .q .rcx { base := some .rbp, disp := 0x1e0 }, 7⟩,
     ⟨.mov .q (.reg .r14) (.mem { base := some .rcx, disp := 0x8 }), 4⟩,
     ⟨.bin .add .q (.reg .r14) (.reg .rcx), 3⟩,
     ⟨.mov .q (.reg .rax) (.mem { base := some .rcx, disp := 0x10 }), 4⟩,
     ⟨.mov .q (.mem { base := some .rsp }) (.reg .rax), 4⟩,
     ⟨.bin .cmp .q (.mem { base := some .r14 }) (.imm 0x2), 4⟩,
     ⟨.jcc .ne 0x3f0, 6⟩]
  | .at150 =>
    [⟨.bin .cmp .q (.mem { base := some .rsp }) (.imm 0x1), 5⟩,
     ⟨.jcc .be 0x3e5, 6⟩]
  | .at161 =>
    [⟨.lea .q .rcx { base := some .r14, disp := 0x20 }, 4⟩,
     ⟨.bin .cmp .q (.mem { base := some .rcx }) (.imm 0x1), 4⟩,
     ⟨.jcc .ne 0x3d7, 6⟩]
  | .at175 =>
    [⟨.bin .cmp .q (.mem { base := some .rcx, disp := 0x10 }) (.imm 0x40), 5⟩,
     ⟨.jcc .ne 0x3cc, 6⟩]
  | .at186 =>
    [⟨.mov .q (.mem { base := some .rsp, disp := 0x28 }) (.reg .rcx), 5⟩,
     ⟨.bin .cmp .q (.mem { base := some .rsp }) (.imm 0x2), 5⟩,
     ⟨.jcc .be 0x3bc, 6⟩]
  | .at202 =>
    [⟨.lea .q .rcx { base := some .r14, disp := 0x40 }, 4⟩,
     ⟨.bin .cmp .q (.mem { base := some .rcx }) (.imm 0x1), 4⟩,
     ⟨.jcc .ne 0x3ae, 6⟩]
  | .at216 =>
    [⟨.mov .q (.reg .rdi) (.mem { base := some .rcx, disp := 0x8 }), 4⟩,
     ⟨.bin .add .q (.reg .rdi) (.reg .r13), 3⟩,
     ⟨.mov .q (.reg .rsi) (.mem { base := some .rcx, disp := 0x10 }), 4⟩,
     ⟨.bin .cmp .q (.reg .rsi) (.imm 0x8), 4⟩,
     ⟨.jcc .a 0x399, 6⟩]
  | .at237 =>
    [⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩,
     ⟨.jcc .e 0x9, 2⟩]
  | .at242 =>
    [⟨.bin .cmp .b (.mem { base := some .rdi }) (.imm 0x0), 3⟩,
     ⟨.jcc .e 0x38b, 6⟩]
  | .at256 =>
    [⟨.mov .q (.mem { base := some .r12, disp := 0x48 }) (.reg .rax), 5⟩,
     ⟨.mov .q (.reg .r15) (.imm 0x3), 7⟩,
     ⟨.mov .q (.mem { base := some .rsp, disp := 0x8 }) (.imm 0x0), 9⟩,
     ⟨.mov .q (.mem { base := some .rsp, disp := 0x10 }) (.imm 0x0), 9⟩,
     ⟨.mov .q (.mem { base := some .rsp, disp := 0x18 }) (.imm 0x0), 9⟩]
  | .at295 =>
    [⟨.bin .cmp .q (.reg .r15) (.mem { base := some .rsp }), 4⟩,
     ⟨.jcc .ae 0x264, 6⟩]
  | .at305 =>
    [⟨.mov .q (.reg .rcx) (.reg .r15), 3⟩]
  | .at312 =>
    [⟨.bin .add .q (.reg .rcx) (.reg .r14), 3⟩,
     ⟨.bin .cmp .q (.mem { base := some .rcx }) (.imm 0x1), 4⟩,
     ⟨.jcc .ne 0x341, 6⟩]
  | .at325 =>
    [⟨.mov .q (.reg .rsi) (.mem { base := some .rcx, disp := 0x8 }), 4⟩,
     ⟨.bin .add .q (.reg .rsi) (.reg .r13), 3⟩,
     ⟨.mov .q (.reg .rdx) (.mem { base := some .rcx, disp := 0x10 }), 4⟩,
     ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp, disp := 0x8 }), 5⟩,
     ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩,
     ⟨.jcc .e 0x38, 2⟩]
  | .at346 =>
    [⟨.mov .q (.reg .r8) (.mem { base := some .rsp, disp := 0x20 }), 5⟩,
     ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩]
  | .at353 =>
    [⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩,
     ⟨.jcc .b 0xa, 2⟩]
  | .at358 =>
    [⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩,
     ⟨.jcc .a 0x27, 2⟩]
  | .at363 =>
    [⟨.jmp (.rel 0x316), 5⟩]
  | .at368 =>
    [⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩,
     ⟨.jcc .ae 0x30d, 6⟩]
  | .at377 =>
    [⟨.movx .zero .d .b .rax (.mem { base := some .rdi, index := some .rcx }), 4⟩,
     ⟨.movx .zero .d .b .r9 (.mem { base := some .rsi, index := some .rcx }), 5⟩,
     ⟨.bin .cmp .d (.reg .rax) (.reg .r9), 3⟩,
     ⟨.jcc .b 0xb, 2⟩]
  | .at391 =>
    [⟨.jcc .a 0x2f9, 6⟩]
  | .at397 =>
    [⟨.un .inc .q (.reg .rcx), 3⟩,
     ⟨.jmp (.rel 0xffffffffffffffcf#64), 2⟩]
  | .at402 =>
    [⟨.mov .q (.mem { base := some .rsp, disp := 0x8 }) (.reg .rsi), 5⟩,
     ⟨.mov .q (.mem { base := some .rsp, disp := 0x20 }) (.reg .rdx), 5⟩,
     ⟨.mov .q (.reg .r10) (.mem { base := some .rsp, disp := 0x10 }), 5⟩,
     ⟨.bin .cmp .q (.reg .r10) (.imm 0x80), 7⟩,
     ⟨.jcc .ae 0x2d8, 6⟩]
  | .at430 =>
    [⟨.lea .q .rcx { base := some .r15, disp := 0x1 }, 4⟩,
     ⟨.bin .cmp .q (.reg .rcx) (.mem { base := some .rsp }), 4⟩,
     ⟨.jcc .ae 0x2ca, 6⟩]
  | .at448 =>
    [⟨.bin .add .q (.reg .rcx) (.reg .r14), 3⟩]
  | .at455 =>
    [⟨.lea .q .r10 { base := some .r12, index := some .r10, disp := 0x88 }, 8⟩,
     ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩,
     ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩,
     ⟨.mov .d (.mem { base := some .r10 }) (.reg .rax), 3⟩,
     ⟨.mov .d (.mem { base := some .r10, disp := 0x4 }) (.reg .rdx), 4⟩,
     ⟨.mov .q (.reg .rax) (.mem { base := some .rcx }), 3⟩,
     ⟨.mov .d (.mem { base := some .r10, disp := 0x10 }) (.reg .rax), 4⟩,
     ⟨.mov .q (.reg .r8) (.mem { base := some .rcx, disp := 0x8 }), 4⟩,
     ⟨.mov .q (.reg .r9) (.mem { base := some .rcx, disp := 0x10 }), 4⟩,
     ⟨.bin .cmp .q (.reg .rax) (.imm 0x1), 4⟩,
     ⟨.jcc .e 0x2d, 2⟩]
  | .at497 =>
    [⟨.mov .d (.reg .rax) (.imm 0x1), 5⟩,
     ⟨.bin .cmp .q (.reg .r9) (.imm 0x37), 4⟩,
     ⟨.jcc .be 0xf, 2⟩]
  | .at512 =>
    [⟨.bin .add .q (.reg .rax) (.imm 0x8), 4⟩,
     ⟨.shift .shr .q (.reg .rax) (.imm8 0x3), 4⟩,
     ⟨.un .inc .q (.reg .rax), 3⟩]
  | .at523 =>
    [⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩,
     ⟨.bin .add .q (.reg .r9) (.reg .rax), 3⟩,
     ⟨.mov .d (.mem { base := some .r10, disp := 0x8 }) (.reg .r8), 4⟩,
     ⟨.mov .d (.mem { base := some .r10, disp := 0xc }) (.reg .r9), 4⟩,
     ⟨.jmp (.rel 0x158), 5⟩]
  | .at542 =>
    [⟨.mov .d (.mem { base := some .r10, disp := 0x8 }) (.reg .r8), 4⟩,
     ⟨.mov .d (.mem { base := some .r10, disp := 0xc }) (.reg .r9), 4⟩,
     ⟨.bin .add .q (.reg .r8) (.reg .r13), 3⟩,
     ⟨.lea .q .r11 { disp := 0x270, ripRel := true }, 7⟩,
     ⟨.bin .cmp .q (.reg .rdx) (.imm 0x2), 4⟩,
     ⟨.jcc .ne 0x55, 2⟩]
  | .at569 =>
    [⟨.bin .cmp .w (.reg .rax) (.mem { base := some .r11 }), 4⟩,
     ⟨.jcc .ne 0x24, 2⟩]
  | .at575 =>
    [⟨.bin .cmp .q (.reg .r9) (.imm 0x2), 4⟩,
     ⟨.jcc .ne 0x23d, 6⟩]
  | .at589 =>
    [⟨.bin .cmp .w (.reg .rcx) (.mem { base := some .r11, disp := 0x2 }), 5⟩,
     ⟨.jcc .ne 0x22e, 6⟩]
  | .at600 =>
    [⟨.bin .or .q (.mem { base := some .rsp, disp := 0x18 }) (.imm 0x1), 6⟩,
     ⟨.jmp (.rel 0x113), 5⟩]
  | .at611 =>
    [⟨.bin .cmp .w (.reg .rax) (.mem { base := some .r11, disp := 0x4 }), 5⟩,
     ⟨.jcc .ne 0x108, 6⟩]
  | .at622 =>
    [⟨.bin .cmp .q (.reg .r9) (.imm 0x4), 4⟩,
     ⟨.jcc .ne 0xfe, 6⟩]
  | .at632 =>
    [⟨.mov .d (.reg .rcx) (.mem { base := some .r8 }), 3⟩,
     ⟨.mov .d (.mem { base := some .r12, disp := 0x50 }) (.reg .rcx), 5⟩,
     ⟨.bin .or .q (.mem { base := some .r12, disp := 0x78 }) (.imm 0x1), 6⟩,
     ⟨.jmp (.rel 0xeb), 5⟩]
  | .at651 =>
    [⟨.bin .cmp .q (.reg .rdx) (.imm 0x3), 4⟩,
     ⟨.jcc .ne 0x73, 2⟩]
  | .at660 =>
    [⟨.movx .zero .d .b .rcx (.mem { base := some .rsi, disp := 0x2 }), 4⟩]
  | .at667 =>
    [⟨.bin .or .d (.reg .rax) (.reg .rcx), 2⟩,
     ⟨.bin .cmp .d (.reg .rax) (.mem { base := some .r11, disp := 0x8 }), 4⟩,
     ⟨.jcc .ne 0x34, 2⟩]
  | .at675 =>
    [⟨.bin .cmp .q (.reg .r9) (.imm 0x2), 4⟩,
     ⟨.jcc .a 0xc9, 6⟩]
  | .at685 =>
    [⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩,
     ⟨.jcc .e 0xa, 2⟩]
  | .at690 =>
    [⟨.bin .cmp .b (.mem { base := some .r8 }) (.imm 0x0), 4⟩,
     ⟨.jcc .e 0xba, 6⟩]
  | .at700 =>
    [⟨.mov .q (.reg .rdi) (.reg .r8), 3⟩,
     ⟨.mov .q (.reg .rsi) (.reg .r9), 3⟩]
  | .at711 =>
    [⟨.mov .q (.mem { base := some .r12, disp := 0x58 }) (.reg .rax), 5⟩,
     ⟨.bin .or .q (.mem { base := some .r12, disp := 0x78 }) (.imm 0x2), 6⟩,
     ⟨.jmp (.rel 0x9f), 5⟩]
  | .at727 =>
    [⟨.bin .cmp .d (.reg .rax) (.mem { base := some .r11, disp := 0xc }), 4⟩,
     ⟨.jcc .ne 0x95, 6⟩]
  | .at737 =>
    [⟨.bin .cmp .q (.reg .r9) (.imm 0x10), 4⟩,
     ⟨.jcc .ne 0x8b, 6⟩]
  | .at747 =>
    [⟨.mov .q (.reg .rcx) (.mem { base := some .r8 }), 3⟩,
     ⟨.mov .q (.mem { base := some .r12, disp := 0x60 }) (.reg .rcx), 5⟩,
     ⟨.mov .q (.reg .rcx) (.mem { base := some .r8, disp := 0x8 }), 4⟩,
     ⟨.mov .q (.mem { base := some .r12, disp := 0x68 }) (.reg .rcx), 5⟩,
     ⟨.bin .or .q (.mem { base := some .r12, disp := 0x78 }) (.imm 0x4), 6⟩,
     ⟨.jmp (.rel 0x72), 2⟩]
  | .at772 =>
    [⟨.bin .cmp .q (.reg .rdx) (.imm 0x4), 4⟩,
     ⟨.jcc .ne 0x31, 2⟩]
  | .at778 =>
    [⟨.mov .d (.reg .rax) (.mem { base := some .rsi }), 2⟩,
     ⟨.bin .cmp .d (.reg .rax) (.mem { base := some .r11, disp := 0x10 }), 4⟩,
     ⟨.jcc .ne 0x64, 2⟩]
  | .at786 =>
    [⟨.bin .cmp .q (.reg .r9) (.imm 0x2), 4⟩,
     ⟨.jcc .a 0x5e, 2⟩]
  | .at792 =>
    [⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩,
     ⟨.jcc .e 0x6, 2⟩]
  | .at797 =>
    [⟨.bin .cmp .b (.mem { base := some .r8 }) (.imm 0x0), 4⟩,
     ⟨.jcc .e 0x53, 2⟩]
  | .at803 =>
    [⟨.mov .q (.reg .rdi) (.reg .r8), 3⟩,
     ⟨.mov .q (.reg .rsi) (.reg .r9), 3⟩]
  | .at814 =>
    [⟨.mov .q (.mem { base := some .r12, disp := 0x70 }) (.reg .rax), 5⟩,
     ⟨.bin .or .q (.mem { base := some .r12, disp := 0x78 }) (.imm 0x8), 6⟩,
     ⟨.jmp (.rel 0x3b), 2⟩]
  | .at827 =>
    [⟨.bin .cmp .q (.reg .rdx) (.imm 0x9), 4⟩,
     ⟨.jcc .ne 0x35, 2⟩]
  | .at833 =>
    [⟨.mov .q (.reg .rax) (.mem { base := some .rsi }), 3⟩,
     ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .r11, disp := 0x18 }), 4⟩,
     ⟨.jcc .ne 0x2c, 2⟩]
  | .at842 =>
    [⟨.movx .zero .d .b .rax (.mem { base := some .rsi, disp := 0x8 }), 4⟩,
     ⟨.bin .cmp .b (.reg .rax) (.mem { base := some .r11, disp := 0x20 }), 4⟩,
     ⟨.jcc .ne 0x22, 2⟩]
  | .at852 =>
    [⟨.bin .cmp .q (.reg .r9) (.imm 0x21), 4⟩,
     ⟨.jcc .ne 0x128, 6⟩]
  | .at862 =>
    [⟨.lea .q .rdi { base := some .r12, disp := 0x20 }, 5⟩,
     ⟨.mov .q (.reg .rsi) (.reg .r8), 3⟩,
     ⟨.mov .d (.reg .rdx) (.imm 0x21), 5⟩]
  | .at880 =>
    [⟨.bin .or .q (.mem { base := some .rsp, disp := 0x18 }) (.imm 0x2), 6⟩]
  | .at886 =>
    [⟨.un .inc .q (.mem { base := some .rsp, disp := 0x10 }), 5⟩,
     ⟨.lea .q .rcx { base := some .r15, disp := 0x1 }, 4⟩,
     ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩]
  | .at902 =>
    [⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩,
     ⟨.bin .add .q (.reg .rcx) (.mem { base := some .rax, disp := 0x18 }), 4⟩,
     ⟨.mov .q (.reg .r15) (.reg .rcx), 3⟩,
     ⟨.jmp (.rel 0xfffffffffffffd92#64), 5⟩]
  | .at917 =>
    [⟨.bin .cmp .q (.mem { base := some .rsp, disp := 0x18 }) (.imm 0x3), 6⟩,
     ⟨.jcc .ne 0xe5, 6⟩]
  | .at929 =>
    [⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 0x10 }), 5⟩,
     ⟨.mov .q (.mem { base := some .r12, disp := 0x80 }) (.reg .rax), 8⟩,
     ⟨.lea .q .rdi { base := some .r12, disp := 0x20 }, 5⟩,
     ⟨.lea .q .rsi { base := some .rbp, disp := 0x178 }, 7⟩]
  | .at959 =>
    [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
     ⟨.jcc .ne 0xbe, 6⟩]
  | .at968 =>
    [⟨.lea .q .rdi { base := some .rbp, disp := 0x178 }, 7⟩,
     ⟨.mov .d (.reg .rsi) (.imm 0x40), 5⟩,
     ⟨.lea .q .rdx { base := some .r12 }, 4⟩,
     ⟨.mov .d (.reg .rcx) (.imm 0x1), 5⟩]
  | .at994 =>
    [⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 0x28 }), 5⟩,
     ⟨.mov .q (.reg .rsi) (.mem { base := some .rcx, disp := 0x8 }), 4⟩,
     ⟨.bin .add .q (.reg .rsi) (.reg .r13), 3⟩,
     ⟨.lea .q .rdi { base := some .rbp, disp := 0x8 }, 4⟩,
     ⟨.mov .d (.reg .rdx) (.imm 0x40), 5⟩]
  | .at1020 =>
    [⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 0x28 }), 5⟩,
     ⟨.mov .q (.reg .r15) (.mem { base := some .rcx, disp := 0x8 }), 4⟩,
     ⟨.bin .add .q (.reg .r15) (.imm 0x40), 4⟩,
     ⟨.mov .q (.reg .rax) (.mem { base := some .r14, disp := 0x8 }), 4⟩,
     ⟨.bin .add .q (.reg .rax) (.mem { base := some .r14, disp := 0x10 }), 4⟩,
     ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩,
     ⟨.mov .q (.mem { base := some .rsp, disp := 0x8 }) (.reg .rax), 5⟩,
     ⟨.lea .q .rdi { base := some .rbp, disp := 0x48 }, 4⟩,
     ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩,
     ⟨.mov .d (.reg .rdx) (.imm 0xc0), 5⟩]
  | .at1066 =>
    [⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩,
     ⟨.lea .q .rsi { base := some .r13, index := some .r15 }, 5⟩,
     ⟨.mov .q (.reg .rdx) (.mem { base := some .rsp, disp := 0x8 }), 5⟩]
  | .at1084 =>
    [⟨.lea .q .rdi { base := some .rbp, disp := 0x48 }, 4⟩,
     ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩,
     ⟨.bin .sub .q (.reg .rsi) (.reg .rdi), 3⟩,
     ⟨.lea .q .rdx { base := some .rbp, disp := 0x1b8 }, 7⟩,
     ⟨.mov .d (.reg .rcx) (.imm 0x1), 5⟩]
  | .at1111 =>
    [⟨.lea .q .rdi { base := some .r12, disp := 0x20 }, 5⟩,
     ⟨.lea .q .rsi { base := some .rbp, disp := 0x1b8 }, 7⟩,
     ⟨.lea .q .rdx { base := some .rbp, disp := 0x8 }, 4⟩,
     ⟨.lea .q .rcx { base := some .rbp, disp := 0x1d8 }, 7⟩]
  | .at1139 =>
    [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
     ⟨.jcc .ne 0xe, 2⟩]
  | .at1144 =>
    [⟨.bin .cmp .q (.mem { base := some .rbp, disp := 0x1d8 }) (.imm 0x0), 8⟩,
     ⟨.jcc .e 0x4, 2⟩]
  | .at1154 =>
    [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
     ⟨.jmp (.rel 0x5), 2⟩]
  | .at1158 =>
    [⟨.mov .d (.reg .rax) (.imm 0x4), 5⟩]
  | .at1163 =>
    [⟨.bin .add .q (.reg .rsp) (.imm 0x38), 4⟩,
     ⟨.pop .q (.reg .r15), 2⟩,
     ⟨.pop .q (.reg .r14), 2⟩,
     ⟨.pop .q (.reg .r13), 2⟩,
     ⟨.pop .q (.reg .r12), 2⟩,
     ⟨.pop .q (.reg .rbp), 1⟩,
     ⟨.pop .q (.reg .rbx), 1⟩,
     ⟨.ret, 1⟩]

set_option maxHeartbeats 9500000 in
set_option maxRecDepth 18000 in
theorem Block.checked (b : Block) (layout : LinkLayout) :
    checkPath layout b.pc b.ops = true := by
  cases b <;> cases layout <;> decide +kernel

theorem Block.replay (b : Block) {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + BitVec.ofNat 64 b.pc)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grants : DataGrants a b.ops s) (done : (execute b.ops s).ms = none) :
    LinkedReplay (family base layout) a s (parentTrace b.ops s) (execute b.ops s) :=
  path_replay (b.checked layout) pc image code grants done

end Discv5.ENRDecode.X86_64
